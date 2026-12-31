import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplexFullAssembly
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOrthogonalCharts

/-! # Reflection of the normalized principal series of complex even special orthogonal groups -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC SelfDualBlocks ClassicalForm Langlands.RealReductive SmoothModel
  MeasureTheory EvenOrthogonal.MatrixModel
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)
open scoped _root_.Matrix

section CompactPicture

universe u v w

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A H} {c : Component H G} {P Q : ParabolicPair R}
  (e : c.Outer P Q) (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

private def compactTwist : R.maximalCompact ≃ₜ* R.maximalCompact where
  toFun k := ⟨_, e.compact _ k.property⟩
  invFun k := ⟨_, e.compact _ k.property⟩
  left_inv k := Subtype.ext (c.twist_twice k)
  right_inv k := Subtype.ext (c.twist_twice k)
  map_mul' k l := Subtype.ext (map_mul c.τ (k : H) (l : H))
  continuous_toFun := (c.continuous_twist.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (c.continuous_twist.comp continuous_subtype_val).subtype_mk _

private theorem compactTwist_preserving :
    MeasurePreserving (compactTwist e) R.maximalCompactHaar R.maximalCompactHaar := by
  refine ⟨(compactTwist e).continuous.measurable, ?_⟩
  have : IsProbabilityMeasure (R.maximalCompactHaar.map (compactTwist e)) :=
    (Measure.isProbabilityMeasure_map_iff (compactTwist e).continuous.measurable.aemeasurable).2
      inferInstance
  have : (R.maximalCompactHaar.map (compactTwist e)).IsHaarMeasure :=
    (compactTwist e).isHaarMeasure_map _
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

local notation "σ'" => e.act σ
local notation "ν'" => e.parameter ν
local notation "T" => e.translateByτ σ ν

private theorem translate_surjective : Function.Surjective (T) := by
  intro F
  have h := (e.symm.pull (σ') (ν') (τ := σ) (.id ℂ σ.Space) (by
    intro m v
    change σ.action (e.levi (e.levi.symm m)) v = σ.action m v
    rw [ContinuousMulEquiv.apply_symm_apply]) F).property
  change (fun x => F.val (c.τ x)) ∈ P.normalizedInductionSmooth σ (e.symm.parameter (ν')) at h
  rw [e.symm_parameter] at h
  refine ⟨⟨_, h⟩, Subtype.ext (funext fun x => ?_)⟩
  change F.val (c.τ (c.τ x)) = F.val x
  rw [c.twist_twice]

/-- Compact pullback extends the translated sections to the induced Hilbert spaces. -/
private theorem induction_outer :
    IsUnitaryEquivalent (pullback (P.normalizedInduction σ ν) c.τ.toMonoidHom c.continuous_twist)
      (Q.normalizedInduction (σ') (ν')) := by
  let U : Lp σ.Space 2 R.maximalCompactHaar →ₗᵢ[ℂ] Lp σ.Space 2 R.maximalCompactHaar :=
    Lp.compMeasurePreservingₗᵢ ℂ (compactTwist e) (compactTwist_preserving e)
  have hU (F : P.normalizedInductionSmooth σ ν) :
      U (P.normalizedInductionRestrict σ ν F) = Q.normalizedInductionRestrict (σ') (ν') ((T) F) := by
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving _ (compactTwist_preserving e)).trans ?_
    exact ((compactTwist_preserving e).quasiMeasurePreserving.ae_eq_comp
      (P.coeFn_normalizedInductionRestrict σ ν F)).trans
        (Q.coeFn_normalizedInductionRestrict (σ') (ν') ((T) F)).symm
  have hmap : Set.MapsTo U (LinearMap.range (P.normalizedInductionRestrict σ ν))
      (LinearMap.range (Q.normalizedInductionRestrict (σ') (ν'))) := by
    rintro _ ⟨F, rfl⟩
    exact ⟨(T) F, (hU F).symm⟩
  let V : P.normalizedInductionSpace σ ν →ₗᵢ[ℂ] Q.normalizedInductionSpace (σ') (ν') :=
    { toFun := fun x => ⟨U x, (hmap.closure U.continuous) x.property⟩
      map_add' := fun x y => Subtype.ext (map_add U x.val y.val)
      map_smul' := fun a x => Subtype.ext (map_smul U a x.val)
      norm_map' := fun x => U.norm_map x.val }
  have hV (F : P.normalizedInductionSmooth σ ν) :
      V (P.normalizedInductionEmbed σ ν F) = Q.normalizedInductionEmbed (σ') (ν') ((T) F) :=
    Subtype.ext (hU F)
  have hv : Function.Surjective V := by
    intro y
    refine closure_minimal ?_ V.isometry.isClosedEmbedding.isClosed_range
      (Q.denseRange_normalizedInductionEmbed (σ') (ν') y)
    rintro _ ⟨F, rfl⟩
    obtain ⟨F, rfl⟩ := translate_surjective e σ ν F
    exact ⟨_, hV F⟩
  refine ⟨LinearIsometryEquiv.ofSurjective V hv, fun g x => ?_⟩
  refine congrFun ((P.denseRange_normalizedInductionEmbed σ ν).equalizer
    (V.continuous.comp ((P.normalizedInduction σ ν).action (c.τ g)).continuous)
    (((Q.normalizedInduction (σ') (ν')).action g).continuous.comp V.continuous) ?_) x
  funext F
  change V ((P.normalizedInduction σ ν).action (c.τ g) (P.normalizedInductionEmbed σ ν F)) =
    (Q.normalizedInduction (σ') (ν')).action g (V (P.normalizedInductionEmbed σ ν F))
  rw [P.normalizedInduction_action_embed, hV, hV, Q.normalizedInduction_action_embed]
  apply congrArg (Q.normalizedInductionEmbed (σ') (ν'))
  apply Subtype.ext
  funext y
  change F.val ((c.τ g)⁻¹ * c.τ y) = F.val (c.τ (g⁻¹ * y))
  rw [map_mul, map_inv]

end CompactPicture

section Reflection

variable (m : ℕ)

local notation "a" => mid m
local notation "b" => mid' m
local notation "s" => Equiv.swap (mid m) (mid' m)
local notation "ε₀" => epsilon m true ℂ
local notation "R" => orthogonalComplex m
local notation "P" => FlagPair.pair (evenBorel m)
local notation "C" => evenCharts m true ℂ (isPositive_ofStar_complexMatrix _)
local notation "r" => complexCharts m

private theorem ad_entry (X : evenMat m ℂ) (i j : Coord m) :
    (R).ad (ε₀) X i j = X ((s) i) ((s) j) := by
  rw [RealReductiveGroup.ad_apply]
  let u := monomial (s) (1 : Coord m → ℂˣ)
  change (u.val * X * (u⁻¹).val) i j = _
  have hs (k l : Coord m) (h : k ≠ (s) l) : l ≠ (s) k := by
    intro h'
    apply h
    rw [h', Equiv.swap_apply_self]
  unfold u
  rw [Matrix.mul_apply, Finset.sum_eq_single ((s) j)]
  · rw [monomial_inv_apply, Equiv.swap_apply_self, ite_eq_left rfl, Pi.one_apply, inv_one,
      Units.val_one, mul_one, Matrix.mul_apply, Finset.sum_eq_single ((s) i)]
    · rw [monomial_apply, Equiv.swap_apply_self, ite_eq_left rfl, Pi.one_apply, Units.val_one, one_mul]
    · intro k _ hk
      rw [monomial_apply, ite_eq_right (hs k i hk), zero_mul]
    · simp
  · intro k _ hk
    rw [monomial_inv_apply, ite_eq_right (hs k j hk), mul_zero]
  · simp

/-- The infinitesimal form equation kills the only possible crossing entry. -/
private theorem middle_zero {X : evenMat m ℂ} (hX : X ∈ (R).lieAlgebra) :
    X a b = 0 := by
  have h := ((orthogonalLie m true ℂ (isPositive_ofStar_complexMatrix _)).mem X).mp hX a b
  change X (mid' m).rev (mid m).rev * 1 + 1 * X a b = 0 at h
  rw [rev_mid', rev_mid, mul_one, one_mul, ← two_mul] at h
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

private theorem swap_order (i j : Coord m) (h : borelLabel _ j ≤ borelLabel _ i) :
    borelLabel _ ((s) j) ≤ borelLabel _ ((s) i) ∨ (s) i = a ∧ (s) j = b := by
  unfold borelLabel at *
  simp only [Equiv.swap_apply_def, Fin.ext_iff, val_mid, val_mid']
  split_ifs <;> (try simp only [val_mid, val_mid', and_self, or_true]) <;> omega

private theorem preserves_parabolic : (C).ε ∈ ((r).inclusion.ambient P).parabolicSubgroup := by
  change (ε₀) ∈ ((evenInclusion m true ℂ (isPositive_ofStar_complexMatrix _)).ambient
    (specialFlag m true ℂ (isPositive_ofStar_complexMatrix _) (borelLabel _)
      (fun i => borelLabel_rev _ i)).pair).parabolicSubgroup
  erw [ambient_specialFlag m true ℂ (isPositive_ofStar_complexMatrix _) (borelLabel _)
    (fun i => borelLabel_rev _ i), ParabolicPair.mem_parabolicSubgroup]
  let F := orthogonalFlag m true ℂ (isPositive_ofStar_complexMatrix _) (borelLabel _)
    (fun i => borelLabel_rev _ i)
  have stable (L : Submodule ℝ (evenMat m ℂ))
      (hL : ∀ X ∈ L, (R).ad (ε₀) X ∈ L) : L.map ((R).ad (ε₀)) = L := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (fun X hX => hL X hX)) ?_
    intro X hX
    refine ⟨_, hL X hX, ?_⟩
    rw [← RealReductiveGroup.ad_mul, epsilon_square, RealReductiveGroup.ad_one]
  change F.pair.parabolicSubalgebra.map ((R).ad (ε₀)) = F.pair.parabolicSubalgebra
  rw [F.pair.parabolicSubalgebra_eq, Submodule.map_sup]
  congr 1
  · apply stable
    intro X hX
    obtain ⟨hl, hd⟩ := (F.mem_leviLie_iff _).mp hX
    refine (F.mem_leviLie_iff _).mpr ⟨(R).ad_mem_lieAlgebra_of_mem _ hl, fun i j hij => ?_⟩
    rw [ad_entry]
    exact hd _ _ fun h => hij (congrArg _ ((s).injective (borelLabel_injective _ h)))
  · apply stable
    intro X hX
    obtain ⟨hl, hu⟩ := (F.mem_nilradical_iff _).mp hX
    refine (F.mem_nilradical_iff _).mpr ⟨(R).ad_mem_lieAlgebra_of_mem _ hl, fun i j hij => ?_⟩
    rw [ad_entry]
    rcases swap_order m i j hij with h | ⟨hi,hj⟩
    · exact hu _ _ h
    · rw [hi, hj, middle_zero m hl]

private def borelOuter : (C).Outer P P := (r).selfOuter P (preserves_parabolic m)

private theorem swap_row (i : Fin (m + 1)) :
    (s) (row .sp i) = if i = Fin.last m then b else row .sp i := by
  rw [← signedPerm_lastSign, signedPerm_apply, revExtend_row, signedMap, lastSign]
  by_cases hi : i = Fin.last m
  · subst i
    simp only [decide_true, ite_true, Equiv.Perm.one_apply]
    exact rev_mid m
  · simp [hi]

private theorem split_middle (X : (P).splitPart) : X.val b b = -X.val a a := by
  let L := specialLie m true ℂ (isPositive_ofStar_complexMatrix _)
  have hx := (L.mem X.val).mp ((P).splitPart_le X.property) a a
  change X.val (mid m).rev (mid m).rev * 1 + 1 * X.val a a = 0 at hx
  rw [rev_mid, mul_one, one_mul] at hx
  exact eq_neg_of_add_eq_zero_left hx

private theorem split_diag (X : (P).splitPart) (i : Coord m) :
    ((borelOuter m).split X).val i i = X.val ((s) i) ((s) i) := by
  unfold borelOuter
  rw [Component.Realized.selfOuter_split]
  exact ad_entry m _ i i

variable (d : Fin (m + 1) → ComplexCharacterData)

private theorem reflected_exponent :
    (borelOuter m).parameter (evenExponent m d) = evenExponent m (reflectData m d) := by
  apply LinearMap.ext
  intro X
  change (∑ i, 2 * (d i).exponent * ((borelOuter m).split X).val (row .sp i) (row .sp i)) =
    ∑ i, 2 * (reflectData m d i).exponent * X.val (row .sp i) (row .sp i)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [split_diag, swap_row, reflectData, lastSign]
  by_cases hi : i = Fin.last m
  · subst i
    simp only [decide_true, ite_true, split_middle]
    change 2 * (d (Fin.last m)).exponent * -X.val a a =
      2 * -(d (Fin.last m)).exponent * X.val a a
    ring
  · simp [hi]

local notation "U" => diagonalUnits _ (evenBorel_zeroLevi_offDiag m)

private theorem levi_middle (g : (P).zeroLeviSubgroup) : (U) g b = ((U) g a)⁻¹ := by
  have hg := (Subgroup.mem_inf.mp g.val.property).1
  rw [mem_isometries, evenGram_eq] at hg
  have hd : g.val.val.val.IsDiag := fun i j hij => evenBorel_zeroLevi_offDiag m _ g.property i j hij
  rw [← hd.diagonal_diag, Matrix.diagonal_transpose] at hg
  have hab := congrArg (fun X : evenMat m ℂ => X a b) hg
  apply eq_inv_of_mul_eq_one_right
  apply Units.ext
  change g.val.val.val a a * g.val.val.val b b = 1
  simpa only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diag_apply, evenForm,
    Matrix.of_apply, rev_mid, ite_true, mul_one] using hab

private theorem levi_diag (g : (P).zeroLeviSubgroup) (i : Coord m) :
    (U) ((borelOuter m).levi g) i = (U) g ((s) i) := by
  apply Units.ext
  have hi := ad_entry m g.val.val.val i i
  rw [RealReductiveGroup.ad_apply] at hi
  exact hi

private theorem reflected_character :
    (evenInducing m (dataCharacter d)).comp (borelOuter m).levi.toMonoidHom =
      evenInducing m (dataCharacter (reflectData m d)) := by
  apply MonoidHom.ext
  intro g
  change evenInducing m _ ((borelOuter m).levi g) = _
  rw [evenInducing_apply, evenInducing_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [levi_diag, swap_row, dataCharacter_reflectData, lastSign]
  by_cases hi : i = Fin.last m
  · subst i
    simp only [decide_true, ite_true, levi_middle, map_inv, Equiv.Perm.one_apply]
    rfl
  · simp [hi]

private theorem reflected_levi :
    (borelOuter m).act (HilbertRepresentation.ofCharacter (evenInducing m (dataCharacter d))
      (continuous_evenInducing m _)) =
    HilbertRepresentation.ofCharacter (evenInducing m (dataCharacter (reflectData m d)))
      (continuous_evenInducing m _) := by
  have h (χ ψ : (P).zeroLeviSubgroup →* ℂˣ) (e : χ = ψ) (hχ : Continuous χ)
      (hψ : Continuous ψ) :
      HilbertRepresentation.ofCharacter χ hχ = HilbertRepresentation.ofCharacter ψ hψ := by
    subst ψ
    rfl
  exact h _ _ (reflected_character m d)
    ((continuous_evenInducing m _).comp (borelOuter m).levi.continuous) (continuous_evenInducing m _)

/-- The middle orthogonal reflection inverts the last inducing character. -/
theorem evenReflection : EvenReflectionStatement m := by
  intro d₀ _
  have h (f g : evenSO m true ℂ →* evenSO m true ℂ) (e : f = g)
      (hf : Continuous f) (hg : Continuous g) :
      pullback (evenPrincipalSeries m d₀) f hf = pullback (evenPrincipalSeries m d₀) g hg := by
    subst g
    rfl
  have he := induction_outer (borelOuter m)
    (HilbertRepresentation.ofCharacter (evenInducing m (dataCharacter d₀))
      (continuous_evenInducing m _)) (evenExponent m d₀)
  rw [reflected_levi, reflected_exponent] at he
  rw [h _ _ (evenReflect_eq_epsilonTwist m) (continuous_evenReflect m)
    (continuous_epsilonTwist _ _ _)]
  exact he

end Reflection

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
