import Langlands.GroupScheme.GenericTorsorDescent
import Langlands.GroupScheme.SchematicHomEquality
import Langlands.AlgebraicGeometry.FibreDenseOpen
import StacksFrontier.AlgebraicGeometry.Variety.GeometricFieldChange.QuasiFiniteCodimensionOne
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-! # Descent of invariant maps from covers that are torsors on a fibrewise dense open -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Langlands.AlgebraicGeometry

open private regular_germ_of_unit_at_fibre_generization from
  Langlands.AlgebraicGeometry.FibreDenseOpen

variable {S X Y : Scheme.{u}} {p : X ⟶ S} {U : X.Opens}

/-- The generic points of the fibre components lie in a dense open of the fibre. -/
private theorem generizationDense_of_dense_fibers [LocallyOfFiniteType p]
    (hd : ∀ s : S, Dense (p.fiberι s ⁻¹' (U : Set X))) : FibreGenerizationDense p U := by
  apply (fibreGenericPoints_subset_iff p _).mp
  intro x hx
  obtain ⟨s, z, hz, rfl⟩ := Set.mem_iUnion.mp hx
  have : LocallyOfFiniteType (p.fiberToSpecResidueField s) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd p (S.fromSpecResidueField s)))
  have : IsLocallyNoetherian (p.fiber s) :=
    LocallyOfFiniteType.isLocallyNoetherian (p.fiberToSpecResidueField s)
  exact scheme_genericPoints_mem_dense_open _ (U.isOpen.preimage (p.fiberι s).continuous) (hd s) hz

/-- A principal open inside the image of an open immersion forces a power of
its equation to kill each element of the kernel on the ambient affine. -/
private lemma exists_pow_mul_eq_zero {Z : Scheme.{u}} (j : Z ⟶ Y) [IsOpenImmersion j]
    (V : Y.affineOpens) (d a : Γ(Y, V.1)) (hd : Y.basicOpen d ≤ j.opensRange)
    (ha : a ∈ j.ker.ideal V) : ∃ n : ℕ, d ^ n * a = 0 := by
  let ρ := (Y.presheaf.map (homOfLE (Y.basicOpen_le d)).op).hom
  have hmem := Ideal.mem_map_of_mem ρ ha
  rw [j.ker.map_ideal_basicOpen V d] at hmem
  have : IsIso (j.app (Y.basicOpen d)) := j.isIso_app _ hd
  have hzero : ρ a = 0 := by
    apply (ConcreteCategory.bijective_of_isIso (j.app (Y.basicOpen d))).1
    rw [map_zero]
    exact j.ideal_ker_le (Y.affineBasicOpen d) hmem
  have : IsLocalization.Away d Γ(Y, Y.basicOpen d) := V.2.isLocalization_basicOpen d
  obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers d) Γ(Y, Y.basicOpen d) a).mp hzero
  exact ⟨n, hn⟩

/-- For a smooth family, a fibrewise dense open pulls back to a schematically
dense open along any flat morphism. The open need not be quasi-compact. -/
theorem FibreGenerizationDense.schematicallyDominant_preimage [Smooth p]
    (h : FibreGenerizationDense p U) (q : Y ⟶ X) [Flat q] :
    IsSchemeTheoreticallyDominant (q ⁻¹ᵁ U).ι := by
  let 𝒱 := Y.isBasis_affineOpens.isOpenCover_mem_and_le
    (X.isBasis_affineOpens.isOpenCover.comap q.base.hom)
  refine ⟨Scheme.IdealSheafData.ext_of_iSup_eq_top (fun V => ⟨_, by exact V.2.1⟩) 𝒱 ?_⟩
  rintro ⟨⟨V, ⟨W, hW⟩⟩, hV, e : V ≤ q ⁻¹ᵁ W⟩
  rw [Scheme.IdealSheafData.ideal_bot, Pi.bot_apply, eq_bot_iff]
  intro a ha
  rw [Ideal.mem_bot]
  apply TopCat.Presheaf.section_ext Y.sheaf
  intro y hy
  obtain ⟨x, hx, hpx, hxy⟩ := h (q y)
  have hyW : q y ∈ W := e hy
  have hxW : x ∈ W := hxy.mem_open W.isOpen hyW
  obtain ⟨b, hb, hxb⟩ := hW.exists_basicOpen_le (V := U) ⟨x, hx⟩ hxW
  have hreg := regular_germ_of_unit_at_fibre_generization p hyW hxy hpx b
    ((X.mem_basicOpen b x hxW).mp hxb)
  let d := q.appLE W V e b
  have hd : Y.basicOpen d ≤ (q ⁻¹ᵁ U).ι.opensRange := by
    rw [Scheme.Opens.opensRange_ι, Scheme.basicOpen_appLE]
    exact inf_le_right.trans (q.preimage_mono hb)
  have hdreg : IsSMulRegular (Y.presheaf.stalk y) (Y.presheaf.germ V y hy d) := by
    let := (q.stalkMap y).hom.toAlgebra
    have : Module.Flat (X.presheaf.stalk (q y)) (Y.presheaf.stalk y) := Flat.stalkMap q y
    have he : Y.presheaf.germ V y hy d =
        q.stalkMap y (X.presheaf.germ W (q y) hyW b) :=
      (Y.presheaf.germ_res_apply (homOfLE e) y hy (q.app W b)).trans
        (q.germ_stalkMap_apply W y hyW b).symm
    rw [he]
    exact hreg.of_flat (S := Y.presheaf.stalk y)
  obtain ⟨n, hn⟩ := exists_pow_mul_eq_zero _ ⟨V, hV⟩ d a hd ha
  apply hdreg.pow n
  change (Y.presheaf.germ V y hy).hom d ^ n * (Y.presheaf.germ V y hy).hom a =
    (Y.presheaf.germ V y hy).hom d ^ n * (Y.presheaf.germ V y hy).hom 0
  rw [← map_pow, ← map_mul, hn, map_zero, mul_zero]

end Langlands.AlgebraicGeometry

namespace Langlands.GroupScheme.SchemeAction

open Langlands.AlgebraicGeometry

variable {X S : Scheme.{u}} {p : X ⟶ S} {W : GroupScheme X} {P : Over X}
  {σ : SchemeAction W P} {U : X.Opens} {C : Over X} [IsSeparated C.hom] {γ : P ⟶ C}

/-- On any flat test scheme, invariant maps identify two lifts, by applying
transitivity over the open and separatedness on the whole test scheme. -/
private lemma invariant_eq_on_flat [Smooth p] (hσ : σ.IsTorsorOn U)
    (hd : FibreGenerizationDense p U) (hγ : σ.IsInvariant γ)
    (R : Over X) [Flat R.hom] (a b : R ⟶ P) : a ≫ γ = b ≫ γ := by
  let V := R.hom ⁻¹ᵁ U
  let T : Over X := Over.mk (V.ι ≫ R.hom)
  let i : T ⟶ R := Over.homMk V.ι rfl
  have hT : Set.range T.hom ⊆ (U : Set X) := by
    rintro _ ⟨t, rfl⟩
    exact t.property
  obtain ⟨w, hw, -⟩ := hσ.2 T hT (i ≫ a) (i ≫ b)
  have he : i ≫ a ≫ γ = i ≫ b ≫ γ := by
    rw [← Category.assoc, ← Category.assoc, ← hw, hγ]
  have : IsSchemeTheoreticallyDominant V.ι := hd.schematicallyDominant_preimage R.hom
  exact SchematicHomEquality.over_hom_ext _ _ V.ι (congrArg (fun f => f.left) he)

/-- Invariance supplies the descent equation on the full kernel pair. -/
private lemma kernelPair_eq [Smooth p] [Flat P.hom] (hσ : σ.IsTorsorOn U)
    (hd : FibreGenerizationDense p U) (hγ : σ.IsInvariant γ) :
    pullback.fst P.hom P.hom ≫ γ.left = pullback.snd P.hom P.hom ≫ γ.left := by
  let R : Over X := Over.mk (pullback.fst P.hom P.hom ≫ P.hom)
  let a : R ⟶ P := Over.homMk (pullback.fst P.hom P.hom) rfl
  let b : R ⟶ P := Over.homMk (pullback.snd P.hom P.hom) pullback.condition.symm
  have : Flat R.hom := inferInstanceAs (Flat (pullback.fst P.hom P.hom ≫ P.hom))
  exact congrArg (fun f => f.left) (invariant_eq_on_flat hσ hd hγ R a b)

/-- A finite flat cover torsorial on a fibrewise dense open of a smooth family
is surjective, and invariant maps to separated targets descend uniquely. -/
theorem genericTorsorDescent : GenericTorsorDescentStatement.{u} := by
  intro X S p _ W P _ _ σ U hσ hU
  have hd : FibreGenerizationDense p U := generizationDense_of_dense_fibers hU
  have hsurj : Surjective P.hom := by
    constructor
    intro x
    obtain ⟨y, hy, -, hyx⟩ := hd x
    exact hyx.mem_closed P.hom.isClosedMap.isClosed_range (hσ.1 hy)
  refine ⟨hsurj, ?_⟩
  intro C _ γ hγ
  have he := kernelPair_eq hσ hd hγ
  have hc : ∀ {Z : Scheme.{u}} (a b : Z ⟶ P.left), a ≫ P.hom = b ≫ P.hom →
      a ≫ γ.left = b ≫ γ.left := by
    intro Z a b hab
    simpa only [pullback.lift_fst_assoc, pullback.lift_snd_assoc] using
      congrArg (fun f => pullback.lift a b hab ≫ f) he
  let s := EffectiveEpi.desc P.hom γ.left hc
  have hs : P.hom ≫ s = γ.left := EffectiveEpi.fac _ _ _
  refine ⟨s, ⟨?_, hs⟩, ?_⟩
  · rw [← cancel_epi P.hom, ← Category.assoc, hs, Over.w γ, Category.comp_id]
  · exact fun t ht => (cancel_epi P.hom).mp (ht.2.trans hs.symm)

end Langlands.GroupScheme.SchemeAction
