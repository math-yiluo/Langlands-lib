import Langlands.AlgebraicGeometry.IndSchemePresentation.DomainConstancy
import Langlands.GroupScheme.Loop.PicardKernel

/-! # Dimension of a framed torsor functor with discrete quotient -/

noncomputable section
set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open IndSchemePresentation

variable {K : Type u} [Field K]
  {J H : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
  [Smooth J.X.hom] [Smooth H.X.hom]
  {f : J ⟶ H} {p : grassmannian (k := CommRingCat.of K) J ⟶
    grassmannian (k := CommRingCat.of K) H}
  (L : PicardLaw (k := CommRingCat.of K) J) (M : PicardLaw (k := CommRingCat.of K) H)

private theorem loop_representative (A : CommAlgCat.{u} K)
    (hs : Function.Surjective (ofCoset (k := CommRingCat.of K) J A))
    (x : Grassmannian (k := CommRingCat.of K) J A) :
    ∃ g : (loop (k := CommRingCat.of K) J).obj A, Quotient.mk _ (ofLoop (k := CommRingCat.of K) J (A := A) g) = x := by
  obtain ⟨c, rfl⟩ := hs x
  induction c using Quotient.inductionOn with
  | _ g => exact ⟨g, rfl⟩

/-- On tests where every source class has a loop representative, compatibility
with loops suffices for multiplicativity. -/
theorem IsLoopMap.mul_of_cosets (hp : IsLoopMap f p) (A : CommAlgCat.{u} K)
    (hs : Function.Surjective (ofCoset (k := CommRingCat.of K) J A))
    (x y : Grassmannian (k := CommRingCat.of K) J A) :
    letI := L.group A
    letI : CommGroup ((grassmannian (k := CommRingCat.of K) H).obj A) := M.group A
    p.app A (x * y) = (p.app A x : Grassmannian (k := CommRingCat.of K) H A) * (p.app A y : Grassmannian (k := CommRingCat.of K) H A) := by
  obtain ⟨g, rfl⟩ := loop_representative A hs x
  obtain ⟨h, rfl⟩ := loop_representative A hs y
  let := L.group A
  let : CommGroup ((grassmannian (k := CommRingCat.of K) H).obj A) := M.group A
  erw [← L.loop_mul, hp A (g * h), hp A g, hp A h]
  exact (congrArg (fun z => Quotient.mk _ (ofLoop (k := CommRingCat.of K) H (A := A) z))
    (MonObj.mul_comp g h f.hom.hom)).trans (M.loop_mul A _ _)

private theorem loop_one (A : CommAlgCat.{u} K) :
    letI := M.group A
    (Quotient.mk _ (ofLoop (k := CommRingCat.of K) H (A := A) (1 : (loop (k := CommRingCat.of K) H).obj A)) :
      Grassmannian (k := CommRingCat.of K) H A) = 1 := by
  let := M.group A
  have h := M.loop_mul A 1 1
  rw [one_mul] at h
  exact (mul_right_cancel (h.symm.trans (one_mul _).symm))

omit [Smooth J.X.hom] [Smooth H.X.hom] in
private theorem natural_app {A B : CommAlgCat.{u} K} (i : A ⟶ B)
    (x : Grassmannian (k := CommRingCat.of K) J A) :
    p.app B (mapGrassmannian (k := CommRingCat.of K) J i x) = mapGrassmannian (k := CommRingCat.of K) H i (p.app A x) :=
  ConcreteCategory.congr_hom (p.naturality i) x

/-- Multiplicativity on integral families follows by restriction to the
geometric generic point when the target is constant on domains. -/
theorem IsLoopMap.mul_of_domain [IsAffineHom J.X.hom] (hp : IsLoopMap f p)
    (hc : FieldCosetComparisonStatement.{u})
    (T : IndSchemePresentation (k := CommRingCat.of K) (grassmannian (k := CommRingCat.of K) H))
    (ht : ConstantOnDomains (grassmannian (k := CommRingCat.of K) H))
    (A : CommAlgCat.{u} K) [IsDomain A] (x y : Grassmannian (k := CommRingCat.of K) J A) :
    letI := L.group A
    letI : CommGroup ((grassmannian (k := CommRingCat.of K) H).obj A) := M.group A
    p.app A (x * y) = (p.app A x : Grassmannian (k := CommRingCat.of K) H A) * (p.app A y : Grassmannian (k := CommRingCat.of K) H A) := by
  let := L.group A
  let : CommGroup ((grassmannian (k := CommRingCat.of K) H).obj A) := M.group A
  let E := AlgebraicClosure (FractionRing A)
  let j := (algebraMap (FractionRing A) E).comp (algebraMap A (FractionRing A))
  let := (j.comp (algebraMap K A)).toAlgebra
  let B := CommAlgCat.of K E
  let i : A ⟶ B := CommAlgCat.ofHom ({ j with commutes' := fun _ => rfl } : A →ₐ[K] E)
  have hi : Function.Injective i :=
    (algebraMap (FractionRing A) E).injective.comp (IsFractionRing.injective A (FractionRing A))
  obtain ⟨z, hz⟩ := ht A ((p.app A x : Grassmannian (k := CommRingCat.of K) H A) * (p.app A y : Grassmannian (k := CommRingCat.of K) H A))
  refine Eq.trans (T.eq_fromGround_of_injective i hi _ z ?_) hz
  let := L.group B
  let : CommGroup ((grassmannian (k := CommRingCat.of K) H).obj B) := M.group B
  change mapGrassmannian (k := CommRingCat.of K) H i (p.app A (x * y)) = _
  have hmul := hp.mul_of_cosets L M B
    (hc (k := CommRingCat.of K) J E (.inl inferInstance)).surjective
  rw [← natural_app, L.natural, hmul, natural_app, natural_app]
  erw [← M.natural i (p.app A x) (p.app A y), ← hz]
  exact ConcreteCategory.congr_hom
    (show (grassmannian (k := CommRingCat.of K) H).map (fromGround A) ≫ (grassmannian (k := CommRingCat.of K) H).map i =
      (grassmannian (k := CommRingCat.of K) H).map (fromGround B) by rw [← Functor.map_comp, fromGround_comp]) z

theorem PicardLaw.map_one {A B : CommAlgCat.{u} K} (i : A ⟶ B) :
    letI := L.group A
    letI := L.group B
    mapGrassmannian (k := CommRingCat.of K) J i 1 = 1 := by
  let := L.group A
  let := L.group B
  have h := L.natural i 1 1
  rw [one_mul] at h
  exact mul_right_cancel (h.symm.trans (one_mul _).symm)

private theorem translate_monic {A : CommAlgCat.{u} K}
    {x : Grassmannian (k := CommRingCat.of K) J A}
    (hx : IsMonicFamily (F := grassmannian (k := CommRingCat.of K) J) x)
    (z : Grassmannian (k := CommRingCat.of K) J (CommAlgCat.of K K)) :
    letI := L.group A
    IsMonicFamily (F := grassmannian (k := CommRingCat.of K) J)
      (x * mapGrassmannian (k := CommRingCat.of K) J (fromGround A) z) := by
  let := L.group A
  intro B a b h
  let := L.group B
  have hconst : mapGrassmannian (k := CommRingCat.of K) J a
      (mapGrassmannian (k := CommRingCat.of K) J (fromGround A) z) =
      mapGrassmannian (k := CommRingCat.of K) J b
      (mapGrassmannian (k := CommRingCat.of K) J (fromGround A) z) := by
    have e := congrArg (grassmannian (k := CommRingCat.of K) J).map
      (show fromGround A ≫ a = fromGround A ≫ b by simp)
    rw [Functor.map_comp, Functor.map_comp] at e
    exact ConcreteCategory.congr_hom e z
  change mapGrassmannian (k := CommRingCat.of K) J a
      (x * mapGrassmannian (k := CommRingCat.of K) J (fromGround A) z) =
    mapGrassmannian (k := CommRingCat.of K) J b
      (x * mapGrassmannian (k := CommRingCat.of K) J (fromGround A) z) at h
  rw [L.natural, L.natural, hconst] at h
  have he := mul_right_cancel h
  exact hx B he

variable {Q : GroupScheme (Spec (CommRingCat.of K))} {L}

/-- Use the actual representing scheme of the kernel as a constant presentation. -/
def kernelStages (Q : GroupScheme (Spec (CommRingCat.of K))) :
    IndSchemePresentation (k := CommRingCat.of K) (Q.affinePointFunctor ⋙ forget GrpCat) :=
  ofScheme Q.X (fun _ => Equiv.refl _) (fun _ _ => rfl)

theorem dim_kernelStages (Q : GroupScheme (Spec (CommRingCat.of K))) :
    (kernelStages Q).dim = topologicalKrullDim Q.X.left := by
  change (⨆ _ : ℕ, topologicalKrullDim Q.X.left) = _
  exact iSup_const

theorem KernelPresentation.le_dim (D : KernelPresentation L p Q)
    (P : IndSchemePresentation (k := CommRingCat.of K) (grassmannian J)) :
    topologicalKrullDim Q.X.left ≤ P.dim := by
  rw [← dim_kernelStages]
  exact (kernelStages Q).dim_le_of_injective P (fun A => D.incl A) D.injective
    (fun i x => (D.natural i x).symm)

include M in
private theorem kernel_translate [IsAlgClosed K] [IsAffineHom J.X.hom] [IsAffineHom H.X.hom]
    (D : KernelPresentation L p Q) (hp : IsLoopMap f p)
    (hf : IsIso ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).map f))
    (hc : FieldCosetComparisonStatement.{u})
    (T : IndSchemePresentation (k := CommRingCat.of K) (grassmannian H))
    (ht : ConstantOnDomains (grassmannian (k := CommRingCat.of K) H))
    {A : CommAlgCat.{u} K} [IsDomain A] (x : Grassmannian (k := CommRingCat.of K) J A) :
    letI := L.group A
    ∃ z : Grassmannian (k := CommRingCat.of K) J (CommAlgCat.of K K),
      x * mapGrassmannian (k := CommRingCat.of K) J (fromGround A) z ∈ Set.range (D.incl A) := by
  let := L.group A
  let : CommGroup ((grassmannian (k := CommRingCat.of K) H).obj (CommAlgCat.of K K)) :=
    M.group _
  obtain ⟨w, hw⟩ := ht A (p.app A x)
  obtain ⟨z, hz⟩ := hp.surjective hf hc K (w⁻¹)
  let := M.group (CommAlgCat.of K K)
  refine ⟨z, (D.range A _).mpr ?_⟩
  erw [hp.mul_of_domain L M hc T ht A, natural_app, hz, ← hw,
    ← M.natural (fromGround A) w (w⁻¹), mul_inv_cancel, M.map_one, loop_one M]

include M in
/-- If the target has constant families on integral domains, the full source
presentation has the dimension of the scheme representing the kernel. -/
theorem KernelPresentation.dim_eq [IsAlgClosed K] [IsAffineHom J.X.hom] [IsAffineHom H.X.hom]
    (D : KernelPresentation L p Q) (hp : IsLoopMap f p)
    (hf : IsIso ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).map f))
    (hc : FieldCosetComparisonStatement.{u})
    (P : IndSchemePresentation (k := CommRingCat.of K) (grassmannian J))
    (T : IndSchemePresentation (k := CommRingCat.of K) (grassmannian H))
    (ht : ConstantOnDomains (grassmannian (k := CommRingCat.of K) H)) :
    P.dim = topologicalKrullDim Q.X.left := by
  refine le_antisymm ?_ (D.le_dim P)
  rw [← dim_kernelStages, dim_le_iff]
  intro A _ x hx
  obtain ⟨z, y, hy⟩ := kernel_translate M D hp hf hc T ht x
  have hm : IsMonicFamily (F := Q.affinePointFunctor ⋙ forget GrpCat) y := by
    have hx' := translate_monic L hx z
    erw [← hy] at hx'
    intro B a b e
    apply hx' B
    change mapGrassmannian (k := CommRingCat.of K) J a (D.incl A y) =
      mapGrassmannian (k := CommRingCat.of K) J b (D.incl A y)
    rw [D.natural, D.natural]
    exact congrArg (D.incl B) e
  exact hm.ringKrullDim_le (kernelStages Q)

end Langlands.GroupScheme.Loop
