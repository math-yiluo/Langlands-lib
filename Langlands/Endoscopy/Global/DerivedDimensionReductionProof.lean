import Langlands.Endoscopy.Global.DerivedDimensionReduction
import Langlands.Endoscopy.Global.AuxiliaryDimensionProof
import Langlands.GroupScheme.LocalGroupIsoBaseChangeEquivalence
import Langlands.GroupScheme.Derived.FieldBaseChangeAssembly
import Langlands.GroupScheme.Derived.BaseChangeElementary
import Langlands.GroupScheme.Rational.SubgroupProductGeometry
import Langlands.GroupScheme.SimplyConnected.CoverPreimageCentralProduct
import Langlands.Stabilization.Elliptic.DualRealization.Transport
import Langlands.Stabilization.Elliptic.DualRealization.MatrixTorus
import Langlands.GroupScheme.Torus.SplitSubtorusRetract
import Langlands.GroupScheme.Torus.RelativeCentralizerReductiveProof
import Langlands.GroupScheme.Torus.RelativeFieldComparison
import Langlands.GroupScheme.Torus.BaseChange

/-! # Proof of the reduction of the derived dimension comparison -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F]

/-- Components that are isomorphic over `F̄` have the same derived dimension. -/
theorem Component.derivedDimension_eq_of_localGroupIso {C C' : Component F}
    (ψ : GroupScheme.LocalGroupIso C'.G C.G (barSpec F)) :
    C.derivedDimension = C'.derivedDimension := by
  unfold Component.derivedDimension
  have := C.reductive.isAffineHom
  have := C.derived.1.isAffineHom
  have := C'.reductive.isAffineHom
  have := C'.derived.1.isAffineHom
  obtain ⟨hs, hc, -⟩ := GroupScheme.CoverPreimage.derivedSubgroup_smooth_connected_affine
    C.reductive C.derived
  obtain ⟨hs', hc', -⟩ := GroupScheme.CoverPreimage.derivedSubgroup_smooth_connected_affine
    C'.reductive C'.derived
  have hb : IsAffineHom (barSpec F).hom := by
    change IsAffineHom (Spec.map _)
    infer_instance
  let e := (GroupScheme.LocalGroupIso.baseChangeIsoEquiv (G := C'.G) (H := C.G)
    (U := barSpec F)).symm ψ
  have hd := C.derived.baseChange_of_eq (barSpec F).hom
    (GroupScheme.derivedSubgroup_baseChange_eq_of_field (barSpec F).hom C.G)
  have hd' := C'.derived.baseChange_of_eq (barSpec F).hom
    (GroupScheme.derivedSubgroup_baseChange_eq_of_field (barSpec F).hom C'.G)
  let b : Spec (CommRingCat.of (AlgebraicClosure F)) ⟶ Spec (CommRingCat.of F) := (barSpec F).hom
  have : IsAffineHom ((GroupScheme.baseChange b).obj C.der).X.hom := by
    change IsAffineHom (Limits.pullback.snd C.der.X.hom _)
    infer_instance
  have : IsAffineHom ((GroupScheme.baseChange b).obj C'.der).X.hom := by
    change IsAffineHom (Limits.pullback.snd C'.der.X.hom _)
    infer_instance
  have h1 := GroupScheme.SubgroupProductOrbit.lie_dimension_baseChange C.der b
  have h2 := GroupScheme.SubgroupProductOrbit.lie_dimension_baseChange C'.der b
  rw [← h1, ← h2]
  let e' : (GroupScheme.baseChange b).obj C'.der ≅ (GroupScheme.baseChange b).obj C.der :=
    hd'.mapIso hd e
  exact (GroupScheme.Lie.dimension_eq_of_iso e').symm

end Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.Global.Realization

open CategoryTheory AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Stabilization.Elliptic
open Stabilization.Geometric Endoscopy.Generic Endoscopy.Parameter

/-- The geometric cocharacter lattice of a chosen maximal torus is free of finite rank. -/
theorem choice_lattice_free_finite {F : Type} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (a : Choice F G) :
    Module.Free ℤ (a.lattice (AlgebraicClosure F)) ∧
      Module.Finite ℤ (a.lattice (AlgebraicClosure F)) := by
  have hs : IsSplitTorus
      ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj a.torus).toGrp :=
    (a.isMaximal.1.baseChange (K := AlgebraicClosure F)).isRelativeTorus.isSplitTorus_of_isAlgClosed
  exact IsSplitTorus.free_finite_cocharacterLattice hs

/-- The derived dimension of a component with a dual model is the number of dual roots plus
the rank of the lattice they span; the set of dual roots is finite. -/
theorem derivedDimension_eq_dualRoots
    (hS1 : GroupScheme.DerivedLieDimensionCorootStatement.{0, 0})
    {F : Type} [Field F] [NumberField F] (C : Component F)
    {L : MatrixLGroup Gal(AlgebraicClosure F/F)} (M : DualModel F C.G L) (a : Choice F C.G) :
    {x | IsDualRoot a L (M.embed a) x}.Finite ∧
      C.derivedDimension = {x | IsDualRoot a L (M.embed a) x}.ncard +
        Module.finrank ℤ (Submodule.span ℤ {x | IsDualRoot a L (M.embed a) x}) := by
  obtain ⟨-, -, -, -, ⟨hK, J, hJ, P, hP, hred, hrange⟩, -⟩ := M.isDual a
  have h := hS1 F C.G C.reductive C.der C.d C.derived a.torus a.inclusion a.isMaximal hK J P
    hP hred
  rw [← hrange]
  refine ⟨Set.finite_range _, ?_⟩
  rw [Set.ncard_range_of_injective P.coroot.injective]
  exact h

/-- The comparison of derived dimensions follows from the structure theory of reductive
groups listed in `DerivedDimensionReductionStatement`. -/
theorem derivedDimensionReduction : DerivedDimensionReductionStatement := by
  intro h1 hS1 hS2 hS3 hS4 F _ _ S D R j
  -- The component `j` is an inner form of the quasi-split component.
  obtain ⟨f, -, -⟩ := S.twist.compatible
  have hstar : S.twist.star.derivedDimension = (S.G.component j).derivedDimension :=
    Stabilization.Geometric.Component.derivedDimension_eq_of_localGroupIso (f.ψ none (some j))
  rw [← hstar]
  -- Dual roots for both groups.
  let LR : MatrixLGroup Gal(AlgebraicClosure F/F) := ⟨S.L.n, R.galoisGroup, R.connected⟩
  obtain ⟨a⟩ := nonempty_choice F S.twist.star.G S.twist.star.reductive
  obtain ⟨b⟩ := nonempty_choice F R.group.G R.group.reductive
  have := (choice_lattice_free_finite a).1
  have := (choice_lattice_free_finite a).2
  have := (choice_lattice_free_finite b).1
  have := (choice_lattice_free_finite b).2
  obtain ⟨hfinS, hdS⟩ := derivedDimension_eq_dualRoots hS1 S.twist.star S.dualModel a
  obtain ⟨hfinR, hdR⟩ := derivedDimension_eq_dualRoots hS1 R.group R.dualModel b
  obtain ⟨hinj₀, hrange₀, ⟨p₀, w₀, hp₀⟩, hcent₀, -, -⟩ := S.dualModel.isDual a
  obtain ⟨hinj₁, hrange₁, ⟨p₁, w₁, hp₁⟩, hcent₁, -, -⟩ := R.dualModel.isDual b
  -- The dual group of the realization is the identity component of a centralizer.
  let Dd : Subgroup (ComplexGL S.galoisL.n) := D.datum.dual
  have hRdual : LR.dual = Dd := R.dual_eq
  let s : ComplexGL S.galoisL.n := D.datum.s
  have hDdual : (Dd : Set (ComplexGL S.galoisL.n)) =
      connectedComponentIn {g | g ∈ S.galoisL.dual ∧ s * g = g * s} 1 := by
    rw [← S.dual_eq_galois]
    exact D.datum.dual_eq
  have hle : LR.dual ≤ S.galoisL.dual := by
    intro g hg
    have hg' : g ∈ (Dd : Set (ComplexGL S.galoisL.n)) := by
      rw [← hRdual]
      exact hg
    rw [hDdual] at hg'
    exact (connectedComponentIn_subset _ _ hg').1
  have hs : s ∈ S.galoisL.dual := by
    have h' : s * (1 : ComplexGL S.galoisL.n)⁻¹ ∈ S.galoisL.dual := by
      rw [← S.dual_eq_galois]
      exact D.datum.s_mem
    simpa using h'
  -- The dual torus of the realization is its own centralizer in the dual group of `G*`.
  have hS2' := hS2 S.galoisL.dual S.dualModel.algebraic S.galoisL.connected s hs
    D.datum.semisimple _ (DualRealization.isMatrixTorus_range (Module.finBasis ℤ _) _ p₁ w₁ hp₁)
    (fun t ht => by
      rw [← hDdual, ← hRdual]
      exact hrange₁ ht)
    (fun g hg hc => by
      rw [← hDdual, ← hRdual] at hg
      have hg' : g ∈ LR.dual ⊓ Subgroup.centralizer
          ((R.dualModel.embed b).range : Set (ComplexGL S.galoisL.n)) :=
        ⟨hg, Subgroup.mem_centralizer_iff.2 fun t ht => (hc t ht).symm⟩
      rw [hcent₁] at hg'
      exact hg')
  have hcentR : S.galoisL.dual ⊓ Subgroup.centralizer
      ((R.dualModel.embed b).range : Set (ComplexGL S.galoisL.n)) = (R.dualModel.embed b).range := by
    refine le_antisymm (fun g hg => hS2' g hg.1 fun t ht =>
      (Subgroup.mem_centralizer_iff.1 hg.2 t ht).symm) (fun g hg => ⟨hle (hrange₁ hg), ?_⟩)
    exact (hcent₁.ge hg).2
  -- Conjugate the two dual tori.
  obtain ⟨y, hy, ℓ, hyℓ⟩ := DualRealization.exists_latticeEquiv_of_conj_groups h1
    (X := b.lattice (AlgebraicClosure F)) (X' := a.lattice (AlgebraicClosure F))
    (G := S.galoisL.dual) (G' := S.galoisL.dual) S.dualModel.algebraic S.galoisL.connected 1
    (fun g => by simp) (Module.finBasis ℤ _) (Module.finBasis ℤ _) _ _ hinj₁ hinj₀ p₁ p₀ w₁ w₀
    hp₁ hp₀ hcentR hcent₀
  have hℓ : ∀ z', y * R.dualModel.embed b
      (z'.comp (AddMonoidHom.toMultiplicative ℓ.toAddMonoidHom)) * y⁻¹ = S.dualModel.embed a z' :=
    fun z' => by simpa using hyℓ z'
  have hconj : ∀ g, g ∈ S.galoisL.dual → y * g * y⁻¹ ∈ S.galoisL.dual := fun g hg =>
    S.galoisL.dual.mul_mem (S.galoisL.dual.mul_mem hy hg) (S.galoisL.dual.inv_mem hy)
  have hrootR : ∀ x, IsDualRoot b LR (R.dualModel.embed b) x →
      IsDualRoot a S.galoisL (S.dualModel.embed a) (ℓ x) := fun x hx =>
    DualRealization.isDualRoot_of_conj (𝒢 := R.galoisGroup) (c := R.connected)
      (𝒢' := S.galoisL.group) (c' := S.galoisL.connected)
      b a _ _ y (fun g hg => hconj g (hle hg)) ℓ hℓ x hx
  have hrootG : ∀ x, IsDualRoot b S.galoisL (R.dualModel.embed b) x →
      IsDualRoot a S.galoisL (S.dualModel.embed a) (ℓ x) := fun x hx =>
    DualRealization.isDualRoot_of_conj (𝒢 := S.galoisL.group) (c := S.galoisL.connected)
      (𝒢' := S.galoisL.group) (c' := S.galoisL.connected) b a _ _ y hconj ℓ hℓ x hx
  -- Counting roots.
  set A := {x | IsDualRoot a S.galoisL (S.dualModel.embed a) x} with hA
  set B := {x | IsDualRoot b LR (R.dualModel.embed b) x} with hB
  have himg : ℓ '' B ⊆ A := by
    rintro _ ⟨x, hx, rfl⟩
    exact hrootR x hx
  have hcard : B.ncard ≤ A.ncard := by
    rw [← Set.ncard_image_of_injective B ℓ.injective]
    exact Set.ncard_le_ncard himg hfinS
  have hrank : Module.finrank ℤ (Submodule.span ℤ B) ≤ Module.finrank ℤ (Submodule.span ℤ A) := by
    have : Module.Finite ℤ (Submodule.span ℤ A) := Module.Finite.span_of_finite ℤ hfinS
    rw [← LinearEquiv.finrank_map_eq ℓ.toIntLinearEquiv (Submodule.span ℤ B),
      Submodule.map_span]
    exact Submodule.finrank_mono (Submodule.span_mono himg)
  refine ⟨by rw [hdR, hdS]; exact Nat.add_le_add hcard hrank, fun heq => ?_⟩
  rw [hdR, hdS] at heq
  have himgeq : ℓ '' B = A := by
    refine Set.eq_of_subset_of_ncard_le himg ?_ hfinS
    rw [Set.ncard_image_of_injective B ℓ.injective]
    omega
  -- Every root of the dual group of `G*` is a root of the dual group of the realization.
  have hGR : LR.dual = S.galoisL.dual := by
    refine hS3 (b.lattice (AlgebraicClosure F)) S.galoisL.dual LR.dual S.dualModel.algebraic
      S.galoisL.connected S.dualModel.reductive hle _ hinj₁ hrange₁ ⟨p₁, w₁, hp₁⟩ hcentR
      fun x hx => ?_
    have hx' : ℓ x ∈ ℓ '' B := by
      rw [himgeq]
      exact hrootG x hx
    obtain ⟨x', hx'B, he⟩ := hx'
    rw [← ℓ.injective he]
    exact hx'B
  have hDG : Dd = S.galoisL.dual := hRdual.symm.trans hGR
  -- The L-groups determine the quasi-split group.
  refine hS4 F S.twist.star.G R.group.G S.twist.quasiSplit R.quasiSplit S.galoisL.n
    S.galoisL.group R.galoisGroup S.galoisL.connected R.connected S.dualModel R.dualModel
    hGR.symm (Set.range S.projection) S.dense ?_
  rintro _ ⟨w, rfl⟩
  obtain ⟨c, -, hc⟩ := D.datum.split
  obtain ⟨hcw, hcw2⟩ := hc w
  obtain ⟨g', hg', h, hh, hconj'⟩ := R.outer (c w) hcw
  refine ⟨(c w).1, g', h, ?_, ?_, ?_, ?_⟩
  · have := D.datum.le hcw
    change ((c w).1, S.projection (c w).2) ∈ S.galoisL.group at this
    rwa [hcw2] at this
  · rwa [hcw2] at hg'
  · show h ∈ S.galoisL.dual
    rw [← hDG]
    exact hh
  · intro z hz
    change z ∈ S.galoisL.dual at hz
    rw [← hDG] at hz
    exact hconj' z hz

end Langlands.Endoscopy.Global.Realization
