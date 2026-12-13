import Langlands.AbelianScheme.LieOrderBaseChange
import Langlands.AbelianScheme.LieBaseChangeNaturalityProof
import Langlands.AlgebraicGeometry.Modules.AffineSectionsBaseChange
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-! # Characteristic polynomials of Lie actions over local rings -/

noncomputable section

open CategoryTheory AlgebraicGeometry Module
open Langlands.Scheme.Modules
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.AbelianScheme.CM

variable {R S : Type} [CommRing R] [CommRing S] {O : Type} [Ring O]

/-- The order action on global Lie sections with scalars in the affine base ring. -/
def localAction (A : AbelianScheme (Spec (.of R))) (α : O →+* End A) :
    O →+* Module.End R (moduleSpecΓFunctor.obj A.Lie) where
  toFun x := (moduleSpecΓFunctor.map (lieOrderAction A α x).asHom).hom
  map_zero' := by rw [map_zero]; rfl
  map_one' := by rw [map_one]; rfl
  map_add' x y := by rw [map_add]; rfl
  map_mul' x y := by rw [map_mul]; rfl

private theorem charpoly_square {M N : ModuleCat R}
    [Module.Free R M] [Module.Finite R M] [Module.Free R N] [Module.Finite R N]
    (a : M ⟶ M) (b : N ⟶ N) (e : M ≅ N) (h : a ≫ e.hom = e.hom ≫ b) :
    a.hom.charpoly = b.hom.charpoly := by
  have he : e.toLinearEquiv.conj a.hom = b.hom := by
    ext x
    change e.hom (a (e.inv x)) = b x
    rw [← ConcreteCategory.comp_apply, h, ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  rw [← he, LinearEquiv.charpoly_conj]

private theorem charpoly_extended (f : R →+* S) {M : ModuleCat R} {N : ModuleCat S}
    [Module.Free R M] [Module.Finite R M] [Module.Free S N] [Module.Finite S N]
    (a : M ⟶ M) (b : N ⟶ N) (e : (ModuleCat.extendScalars f).obj M ≅ N)
    (h : (ModuleCat.extendScalars f).map a ≫ e.hom = e.hom ≫ b) :
    a.hom.charpoly.map f = b.hom.charpoly := by
  let := f.toAlgebra
  let : Module.Free S ((ModuleCat.extendScalars f).obj M) := inferInstanceAs (Module.Free S (S ⊗[R] M))
  let : Module.Finite S ((ModuleCat.extendScalars f).obj M) :=
    inferInstanceAs (Module.Finite S (S ⊗[R] M))
  exact (a.hom.charpoly_baseChange S).symm.trans (charpoly_square _ _ e h)

private def sectionCoordinates (M : (Spec (.of R)).Modules) {I : Type}
    (b : Γ(M, ⊤) ≃ₗ[Γ(Spec (.of R), ⊤)] (I → Γ(Spec (.of R), ⊤))) :
    moduleSpecΓFunctor.obj M ≃ₗ[R] (I → R) := by
  let c := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  refine {
    __ := b.toAddEquiv.trans (AddEquiv.piCongrRight fun _ => c.toAddEquiv)
    map_smul' := ?_ }
  intro r x
  funext j
  change c (b (c.symm r • (show Γ(M, ⊤) from x)) j) = r * c (b x j)
  rw [b.map_smul, Pi.smul_apply, smul_eq_mul, map_mul, c.apply_symm_apply]

variable [IsLocalRing R] [IsLocalRing S]

private theorem lie_coordinates (A : AbelianScheme (Spec (.of R))) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (moduleSpecΓFunctor.obj A.Lie ≃ₗ[R] (I → R)) := by
  let q := lieFiniteLocalBasisData A
  let s := IsLocalRing.closedPoint R
  have hs : s ∈ ⨆ i, q.X i :=
    (_root_.Opens.coversTop_iff _ q.X).mp q.coversTop ▸
      (show s ∈ (⊤ : (Spec (.of R)).Opens) from trivial)
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hs
  have ht : q.X i = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem (𝟙 (Spec (.of R))) hi
  let I := (q.generators i).I
  let b := localSectionCoordinates (lieFiniteLocalBasisTrivialization A i) (Over.mk (homOfLE ht.ge))
  exact ⟨I, inferInstance, ⟨sectionCoordinates A.Lie b⟩⟩

instance lieSectionsFree (A : AbelianScheme (Spec (.of R))) :
    Module.Free R (moduleSpecΓFunctor.obj A.Lie) := by
  obtain ⟨I, _, ⟨e⟩⟩ := lie_coordinates A
  exact Module.Free.of_equiv e.symm

instance lieSectionsFinite (A : AbelianScheme (Spec (.of R))) :
    Module.Finite R (moduleSpecΓFunctor.obj A.Lie) := by
  obtain ⟨I, _, ⟨e⟩⟩ := lie_coordinates A
  exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

/-- Intertwining an order action by an isomorphism preserves its Lie characteristic polynomials. -/
theorem charpoly_iso {A B : AbelianScheme (Spec (.of R))} (α : O →+* End A)
    (β : O →+* End B) (e : A ≅ B) (x : O)
    (h : (α x).asHom ≫ e.hom = e.hom ≫ (β x).asHom) :
    (localAction A α x).charpoly = (localAction B β x).charpoly := by
  let F := lieFunctor (Spec (.of R)) ⋙ moduleSpecΓFunctor
  refine charpoly_square (moduleSpecΓFunctor.map (lieMap (α x).asHom))
    (moduleSpecΓFunctor.map (lieMap (β x).asHom)) (F.mapIso e) ?_
  change F.map (α x).asHom ≫ F.map e.hom = F.map e.hom ≫ F.map (β x).asHom
  rw [← F.map_comp, h, F.map_comp]

/-- Lie characteristic polynomials commute with arbitrary ring maps between local rings. -/
theorem charpoly_baseChange (f : R →+* S) (A : AbelianScheme (Spec (.of R)))
    (α : O →+* End A) (x : O) :
    let b := Spec.map (CommRingCat.ofHom f)
    (localAction A α x).charpoly.map f =
      (localAction ((baseChange b).obj A) (baseChangeOrderAction b A α) x).charpoly := by
  let φ := CommRingCat.ofHom f
  let b := Spec.map φ
  have : A.Lie.IsQuasicoherent := (lieFiniteLocalBasisData A).quasiCoherentData.isQuasicoherent
  have hn := (lieBaseChangeNaturalityStatements _).1 _ b A A (α x).asHom
    (lieBaseChangeIso b A) (lieBaseChangeIso b A) ((lieBaseChange _) _ b A).1
    ((lieBaseChange _) _ b A).1 (lieBaseChangeIso_characterization b A)
    (lieBaseChangeIso_characterization b A)
  refine charpoly_extended φ.hom (moduleSpecΓFunctor.map (lieMap (α x).asHom))
    (moduleSpecΓFunctor.map (lieMap ((baseChange b).map (α x).asHom)))
    (affineScalarSectionsIso φ A.Lie ≪≫ moduleSpecΓFunctor.mapIso (lieBaseChangeIso b A)) ?_
  simp only [Iso.trans_hom, Functor.mapIso_hom, affineScalarSectionsIso, asIso_hom]
  rw [← Category.assoc, affineScalarSectionsMap_naturality, Category.assoc,
    ← Functor.map_comp, hn, Functor.map_comp, Category.assoc]

end Langlands.AbelianScheme.CM
