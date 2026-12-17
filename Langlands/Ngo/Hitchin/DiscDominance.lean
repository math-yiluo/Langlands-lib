import Langlands.Ngo.Hitchin.Jet
import Langlands.Ngo.Hitchin.CameralNormalization
import Langlands.AlgebraicGeometry.ClosedFibreOpenIntegrality
import Langlands.AlgebraicGeometry.AlgebraicSpace.ReducedClosedSubspaceProof
import StacksFrontier.Topology.Dimension.DimensionLEOne
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.CoordinateModel
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.Smooth

noncomputable section
set_option autoImplicit false
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.AlgebraicSpace
open CommRingCat (ofHom)

namespace Langlands.Ngo.Hitchin.FormalDisc

variable {k K Ω : Type u} [Field k] [Field K] [Field Ω]
  {X : Over (Spec (.of k))} {t : Spec (.of K) ⟶ Spec (.of k)}
  (δ : FormalDisc X t)

private lemma point_section : (Spec.map (ofHom PowerSeries.constantCoeff) ≫ δ.map) ≫
    projection X (Over.mk t) = 𝟙 _ := by
  rw [Category.assoc, δ.over, ← Spec.map_comp, ← Spec.map_id]
  congr 1

private lemma not_constant : ¬ Set.range δ.map ⊆
    Set.range (Spec.map (ofHom PowerSeries.constantCoeff) ≫ δ.map) := by
  let e := Spec.map (ofHom PowerSeries.constantCoeff) ≫ δ.map
  have he : IsClosedImmersion e := isClosedImmersion_of_comp_eq_id _ _ δ.point_section
  intro h
  obtain ⟨g, hg⟩ := Langlands.AlgebraicGeometry.AlgebraicSpace.ReducedClosedSubspace.exists_lift_isClosedImmersion
    e δ.map h
  have hg' : g = Spec.map (ofHom PowerSeries.C) := by
    have eq := congrArg (fun f => f ≫ projection X (Over.mk t)) hg
    change (g ≫ e) ≫ _ = δ.map ≫ _ at eq
    rwa [Category.assoc, show e ≫ _ = 𝟙 _ from δ.point_section, Category.comp_id, δ.over] at eq
  let I := Ideal.span {(PowerSeries.X : PowerSeries K) ^ 2}
  let q := Ideal.Quotient.mk I
  let a := ofHom PowerSeries.C ≫ ofHom q
  have : IsClosedImmersion (Spec.map a ≫ e) := by
    rw [Spec.map_comp, ← hg', Category.assoc, hg]
    exact δ.isClosedImmersion 2
  have : IsClosedImmersion (Spec.map a) := IsClosedImmersion.of_comp_isClosedImmersion _ e
  obtain ⟨r, hr⟩ := surjective_of_isClosedImmersion_SpecMap a (q PowerSeries.X)
  change q (PowerSeries.C r) = q PowerSeries.X at hr
  have hdiv := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hr)
  have hz := PowerSeries.X_pow_dvd_iff.mp hdiv 1 (by decide)
  simp at hz

variable (φ : K →+* Ω)

private lemma extend_not_constant : ¬ (Set.range (δ.extend φ rfl)).Subsingleton := by
  let p := Spec.map (ofHom (PowerSeries.map φ))
  let f : Over.mk (Spec.map (ofHom φ) ≫ t) ⟶ Over.mk t := Over.homMk (Spec.map (ofHom φ)) rfl
  have h : δ.extend φ rfl ≫ ((Over.pullback X.hom).map f).left = p ≫ δ.map := by
    change _ ≫ pullback.lift _ _ _ = _
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, δ.over]
      change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ Spec.map (ofHom φ) = _
      rw [pullback.lift_fst_assoc, ← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext a
      simp
    · rw [Category.assoc, pullback.lift_snd]
      exact (pullback.lift_snd _ _ _).trans (Category.assoc _ _ _).symm
  have dense : DenseRange p := by
    change DenseRange (PrimeSpectrum.comap (PowerSeries.map φ))
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp (PowerSeries.map_injective φ φ.injective)]
    exact bot_le
  let e := Spec.map (ofHom PowerSeries.constantCoeff) ≫ δ.map
  have he : IsClosedImmersion e := isClosedImmersion_of_comp_eq_id _ _ δ.point_section
  have hp : Spec.map (ofHom PowerSeries.constantCoeff) ≫ p =
      Spec.map (ofHom φ) ≫ Spec.map (ofHom PowerSeries.constantCoeff) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
  intro hs
  apply δ.not_constant
  rintro _ ⟨y, rfl⟩
  apply closure_minimal _ (e.isClosedEmbedding.isClosed_range.preimage δ.map.continuous) (dense y)
  rintro _ ⟨z, rfl⟩
  change δ.map (p z) ∈ Set.range e
  let w : Spec (.of Ω) := IsLocalRing.closedPoint Ω
  let z' := Spec.map (ofHom (PowerSeries.constantCoeff (R := Ω))) w
  rw [← Scheme.Hom.comp_apply, ← h, Scheme.Hom.comp_apply,
    hs ⟨z, rfl⟩ ⟨z', rfl⟩, ← Scheme.Hom.comp_apply, h]
  refine ⟨Spec.map (ofHom φ) w, ?_⟩
  change (Spec.map (ofHom φ) ≫ e) w = (Spec.map (ofHom PowerSeries.constantCoeff) ≫ p ≫ δ.map) w
  rw [← Category.assoc (Spec.map (ofHom PowerSeries.constantCoeff)) p, hp, Category.assoc]

private lemma preimage_ne_bot_of_nonconstant {Z Y : Scheme.{u}}
    [IrreducibleSpace Z] [IrreducibleSpace Y] (f : Z ⟶ Y)
    (hdim : topologicalKrullDim Y ≤ 1) (hf : ¬ (Set.range f).Subsingleton)
    (V : Y.Opens) (hV : (V : Set Y).Nonempty) : f ⁻¹ᵁ V ≠ ⊥ := by
  intro he
  have hn : f (genericPoint Z) ∈ (V : Set Y)ᶜ := by
    change genericPoint Z ∉ f ⁻¹ᵁ V
    rw [he]
    exact id
  have hc : ∀ C ∈ irreducibleComponents Y, ¬ C ⊆ (V : Set Y)ᶜ := by
    intro C hC hsub
    have huniv : Set.univ ⊆ C :=
      hC.2 (IrreducibleSpace.isIrreducible_univ _) (Set.subset_univ C)
    obtain ⟨y, hy⟩ := hV
    exact hsub (huniv (Set.mem_univ y)) hy
  have hclosed := Stacks.Topology.Dimension.isClosed_singleton_of_not_irreducibleComponent_subset
    hdim V.isOpen.isClosed_compl hc hn
  apply hf
  apply Set.subsingleton_of_subset_singleton (a := f (genericPoint Z))
  rintro _ ⟨z, rfl⟩
  rw [← hclosed.closure_eq]
  exact specializes_iff_mem_closure.mp ((genericPoint_specializes z).map f.continuous)

/-- Every base change of the disc meets every nonempty open in the base changed curve. -/
theorem extend_preimage_ne_bot [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom]
    {σ : Spec (.of Ω) ⟶ Spec (.of k)} (hσ : Spec.map (ofHom φ) ≫ t = σ)
    (V : (family X (Over.mk σ)).left.Opens)
    (hV : (V : Set (family X (Over.mk σ)).left).Nonempty) : δ.extend φ hσ ⁻¹ᵁ V ≠ ⊥ := by
  subst σ
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have : GeometricallyIntegral X.hom :=
    Langlands.AlgebraicGeometry.geometricallyIntegral_of_smooth_geometricallyConnected _
  let p : (family X (Over.mk (Spec.map (ofHom φ) ≫ t))).left ⟶ Spec (.of Ω) :=
    projection X (Over.mk (Spec.map (ofHom φ) ≫ t))
  have : IsIntegral (family X (Over.mk (Spec.map (ofHom φ) ≫ t))).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton p
  refine preimage_ne_bot_of_nonconstant _ ?_ (δ.extend_not_constant φ) V hV
  exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension p 1

set_option maxHeartbeats 900000 in
/-- A geometric parameter in the generically regular open stays generically regular
on the extended disc. -/
theorem extend_pointSection_ne_bot
    [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom] [Smooth X.hom]
    {C : Over X.left} {A U : Over (Spec (.of k))}
    (e : (schemeYoneda (Spec (.of k))).obj A ≅ base X C) (rs : C.left.Opens) (j : U ⟶ A)
    (hj : genericallyRegular X rs ((Over.pullback X.hom).map j ≫ evaluation X e) = ⊤)
    (b : Spec (.of Ω) ⟶ U.left) (hb : b ≫ U.hom = Spec.map (ofHom φ) ≫ t) :
    let a := pointSection e (b ≫ j.left)
      (by simpa using hb : (b ≫ j.left) ≫ A.hom = Spec.map (ofHom φ) ≫ t)
    (δ.extend φ rfl ≫ a.left) ⁻¹ᵁ rs ≠ ⊥ := by
  intro a
  refine δ.extend_preimage_ne_bot φ rfl (regularOpen X rs a) ?_
  let w : Spec (.of Ω) := IsLocalRing.closedPoint Ω
  have hmem : w ∈ genericallyRegular X rs a := by
    unfold a pointSection
    rw [genericallyRegular_pullback]
    rw [genericallyRegular_pullback] at hj
    have hw : b w ∈ j.left ⁻¹ᵁ genericallyRegular X rs (evaluation X e) := by
      rw [hj]
      trivial
    exact hw
  obtain ⟨y, hy, _⟩ := (mem_genericallyRegular X rs a w).mp hmem
  exact ⟨y, hy⟩

end Langlands.Ngo.Hitchin.FormalDisc
