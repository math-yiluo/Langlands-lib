import Langlands.Geometry.Perverse.GenericRank
import Langlands.Geometry.Perverse.MiddleTruncationProof
import Langlands.Geometry.Perverse.TStructureProof
import Langlands.Geometry.Perverse.LisseSupportBoundProof
import Langlands.Geometry.Perverse.NonzeroLocus
import WeilConjectures.CategoryTheory.Triangulated.TStructure.ShortExact
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-! # Exactness and generic vanishing for perverse sheaves -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped CategoryTheory.Obj
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

variable (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}}

set_option maxHeartbeats 1800000 in
private lemma finite_field_evaluation (k : Type u) [Field k] [IsAlgClosed k]
    (N : Modules ℓ (Spec (.of k))) (h : Mod.IsFinitelyPresented (coeff ℓ _) N) :
    FiniteDimensional (PadicAlgCl ℓ) ((fieldFiber k ℓ).obj N) := by
  obtain ⟨n, ⟨e⟩⟩ := finiteFreeOfSubsingleton ℓ _ N h
  let G := fieldFiber k ℓ
  let L := Mod.regular (coeff ℓ (Spec (.of k)))
  let t : G.obj N ≅ ModuleCat.of _ (Fin n → G.obj L) :=
    G.mapIso e ≪≫ G.mapBiproduct (fun _ : Fin n ↦ L) ≪≫
      ModuleCat.biproductIsoPi (fun _ : Fin n ↦ G.obj L)
  have : FiniteDimensional (PadicAlgCl ℓ) (G.obj L) :=
    Module.Finite.of_surjective (fieldRegularCoordinates k ℓ).symm.toLinearMap
      (fieldRegularCoordinates k ℓ).symm.surjective
  exact Module.Finite.of_surjective t.toLinearEquiv.symm.toLinearMap t.toLinearEquiv.symm.surjective

private lemma finite_evaluateAt (k : Type u) [Field k] [IsAlgClosed k]
    (s : Spec (.of k) ⟶ X) (M : Modules ℓ X)
    (hM : ProEtale.IsConstructibleModuleObject (coeff ℓ X) M) :
    FiniteDimensional (PadicAlgCl ℓ) ((evaluateAt ℓ X k s).obj M) :=
  finite_field_evaluation ℓ k _ (isFinitelyPresented_upperStar_of_isConstructibleModuleObject
    (Profinite.padicAlgClRingObj ℓ) (Field.toIsField k) IsField.isSepClosed_toField
    hM s)

set_option maxHeartbeats 1800000 in
private lemma finite_fiber (x : X) (M : Modules ℓ X)
    (hM : ProEtale.IsConstructibleModuleObject (coeff ℓ X) M) :
    FiniteDimensional (PadicAlgCl ℓ) ((fiber ℓ X x).obj M) := by
  rw [fiber_eq_evaluateAt]
  exact finite_evaluateAt ℓ _ (geometricPoint X x) M hM

/-- All ordinary geometric stalks of bounded constructible complexes are finite-dimensional. -/
theorem finiteDimensional_stalk (K : Db ℓ X) (x : X) (q : ℤ) :
    FiniteDimensional (PadicAlgCl ℓ) ((stalk ℓ X x q).obj K) :=
  finite_fiber ℓ x _ (ordinary_constructible ℓ K q)

variable [IrreducibleSpace X] [TopologicalSpace.NoetherianSpace X]

omit [TopologicalSpace.NoetherianSpace X] in
/-- Only degree `-d` can be seen at the generic point. -/
theorem generic_stalk_vanish (d : ℕ) (hd : topologicalKrullDim X = (d : ℕ∞))
    (K : Heart ℓ X) (q : ℤ) (hq : q ≠ -(d : ℤ)) :
    IsZero ((stalk ℓ X (genericPoint X) q).obj K.obj) := by
  rcases hq.lt_or_gt with h | h
  · have hge := ordinary_of_ge ℓ K.obj 0 d hd.le K.property.2
    exact (fiber ℓ X _).map_isZero ((DerivedCategory.isGE_iff _ _).mp hge q (by omega))
  · by_contra hn
    obtain ⟨hq', hd'⟩ := K.property.1 (genericPoint X) q hn
    rw [genericPoint_closure, IsHomeomorph.topologicalKrullDim_eq _
      (Homeomorph.Set.univ X).isHomeomorph, hd] at hd'
    have : d ≤ (0 - q).toNat := Nat.cast_le.mp hd'
    omega

omit [IrreducibleSpace X] in
/-- Short exact sequences of middle perverse sheaves are exactly the first two
maps of distinguished triangles in the bounded constructible category. -/
theorem heart_shortExact_iff (h : HasMiddleCut ℓ X 0) (S : ShortComplex (Heart ℓ X)) :
    S.ShortExact ↔ ∃ δ : S.X₃.obj ⟶ S.X₁.obj⟦(1 : ℤ)⟧,
      Triangle.mk S.f.hom S.g.hom δ ∈ distTriang (Db ℓ X) := by
  let t := middleTStructure ℓ X h
  let : t.Heart (Heart ℓ X) := t.hasHeartFullSubcategory
  exact t.shortExact_iff_exists_distTriang S

set_option maxHeartbeats 1300000 in
private lemma exact_generic (d : ℕ) (hd : topologicalKrullDim X = (d : ℕ∞))
    (h : HasMiddleCut ℓ X 0) (S : ShortComplex (Heart ℓ X)) (hs : S.ShortExact) :
    (S.map (genericFiber ℓ X d)).ShortExact := by
  obtain ⟨δ, hδ⟩ := (heart_shortExact_iff ℓ h S).mp hs
  let I := (ProEtale.boundedConstructible (coeff ℓ X)).ι
  let T := I.mapTriangle.obj (Triangle.mk S.f.hom S.g.hom δ)
  have ht : T ∈ distTriang _ := I.map_distinguished _ hδ
  let H := DerivedCategory.homologyFunctor (Modules ℓ X) 0
  let G := fiber ℓ X (genericPoint X)
  have ha := (H.homologySequence_exact₁ T ht (-(d : ℤ) - 1) (-(d : ℤ)) (by omega)).map G
  have hb := (H.homologySequence_exact₂ T ht (-(d : ℤ))).map G
  have hc := (H.homologySequence_exact₃ T ht (-(d : ℤ)) (-(d : ℤ) + 1) rfl).map G
  exact ShortComplex.ShortExact.mk' hb
    (ha.mono_g ((generic_stalk_vanish ℓ d hd S.X₃ (-(d : ℤ) - 1) (by omega)).eq_of_src _ _))
    (hc.epi_f ((generic_stalk_vanish ℓ d hd S.X₁ (-(d : ℤ) + 1) (by omega)).eq_of_tgt _ _))

omit [TopologicalSpace.NoetherianSpace X] in
lemma genericRank_zero_iff_stalk (d : ℕ) (K : Heart ℓ X) :
    genericRank ℓ d K = 0 ↔ IsZero ((stalk ℓ X (genericPoint X) (-(d : ℤ))).obj K.obj) := by
  have := finiteDimensional_stalk ℓ K.obj (genericPoint X) (-(d : ℤ))
  exact (Module.finrank_eq_zero_iff_of_free (PadicAlgCl ℓ)
    ((stalk ℓ X (genericPoint X) (-(d : ℤ))).obj K.obj)).trans
    ModuleCat.isZero_iff_subsingleton.symm

private lemma lisse_zero {F : Type u} [Field F] (Y : Over (Spec (.of F)))
    [IrreducibleSpace Y.left] (K : Db ℓ Y.left) (h : LisseCohomology ℓ K)
    (hz : genericPoint Y.left ∉ nonzeroLocus ℓ K) : IsZero K := by
  have ho (q : ℤ) : IsZero ((ordinary ℓ Y.left q).obj K) :=
    isZero_of_generic_fiber ℓ Y _ (h q) (Classical.byContradiction fun hn ↦ hz ⟨q, hn⟩)
  have hK : IsZero K.obj := isZero_of_forall_isZero_homology (Profinite.padicAlgClRingObj ℓ) ho
  rw [IsZero.iff_id_eq_zero]
  apply ObjectProperty.hom_ext
  exact hK.eq_of_src _ _

private lemma stalk_zero_of_open (K : Db ℓ X) (U : X.Opens) (x : U)
    (hz : IsZero ((pull ℓ U.ι).obj K)) (q : ℤ) :
    IsZero ((stalk ℓ X (genericPoint X) q).obj K) := by
  let y : U := ⟨genericPoint X, (genericPoint_specializes x.val).mem_open U.isOpen x.property⟩
  have : TopologicalSpace.NoetherianSpace U.toScheme :=
    U.ι.isOpenEmbedding.isInducing.noetherianSpace
  have hy : U.ι y = genericPoint X := rfl
  rw [← hy]
  exact (isZero_stalk_pull_iff ℓ U.ι K y q).mpr ((isZero_iff_stalks ℓ _).mp hz y q)

set_option maxHeartbeats 1600000 in
private lemma rankZero {F : Type u} [Field F] [PerfectField F] [AlgebraicGeometry.IsReduced X]
    (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a]
    (d : ℕ) (hd : topologicalKrullDim X = (d : ℕ∞)) (K : Heart ℓ X) :
    genericRank ℓ d K = 0 ↔ ∃ U : X.Opens, Nonempty U ∧ IsZero ((pull ℓ U.ι).obj K.obj) := by
  rw [genericRank_zero_iff_stalk]
  constructor
  · intro hz
    obtain ⟨U, _, _, hu, _, hl⟩ := genericLissity F ℓ X a K.obj
    have : IrreducibleSpace U.toScheme := hu
    have : IrreducibleSpace (Over.mk (U.ι ≫ a)).left := hu
    refine ⟨U, inferInstance, lisse_zero ℓ (Over.mk (U.ι ≫ a)) _ hl ?_⟩
    change genericPoint U.toScheme ∉ nonzeroLocus ℓ ((pull ℓ U.ι).obj K.obj)
    rw [nonzeroLocus_pull, Set.mem_preimage]
    rw [genericPoint_eq_of_isOpenImmersion]
    rintro ⟨q, hq⟩
    rcases eq_or_ne q (-(d : ℤ)) with rfl | hn
    · exact hq hz
    exact hq (generic_stalk_vanish ℓ d hd K q hn)
  · rintro ⟨U, ⟨x⟩, hz⟩
    exact stalk_zero_of_open ℓ K.obj U x hz _

set_option maxHeartbeats 1800000 in
/-- The generic fibre in degree `-d` is finite-dimensional and exact. Its rank is
additive and vanishes precisely for objects zero on some nonempty open. -/
theorem genericRank_eq : GenericRankStatement.{u} := by
  intro F _ hF ℓ _ hne X _ _ a _ _ d hd
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian X := ⟨⟩
  have : PerfectField F := by
    rcases hF with hf | ⟨k, hk, hfin, ha, halg⟩
    · infer_instance
    · have : IsAlgClosed F := halg.1
      infer_instance
  have h (K : Heart ℓ X) : FiniteDimensional (PadicAlgCl ℓ) ((genericFiber ℓ X d).obj K) :=
    finiteDimensional_stalk ℓ K.obj _ _
  refine ⟨fun K ↦ ⟨h K, rankZero ℓ a d hd K⟩, fun S hs ↦ ?_⟩
  have he := exact_generic ℓ d hd (hasMiddleCut F hF ℓ hne X a 0) S hs
  have : Module.Finite (PadicAlgCl ℓ) (S.map (genericFiber ℓ X d)).X₁ := h _
  have : Module.Finite (PadicAlgCl ℓ) (S.map (genericFiber ℓ X d)).X₃ := h _
  exact ⟨he, ModuleCat.free_shortExact_finrank_add he rfl rfl⟩

end Langlands.Geometry.Perverse
