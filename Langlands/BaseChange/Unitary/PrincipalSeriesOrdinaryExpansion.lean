import Langlands.BaseChange.Unitary.PrincipalSeriesSphericalCoefficient
import Langlands.BaseChange.Unitary.SimilitudeSphericalEmbedding
import Langlands.Representation.Character.WeightedTest

/-! # Ordinary elementary expansions with the spherical coefficient -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.PrincipalSeries

open _root_.CategoryTheory MeasureTheory Langlands.HarmonicAnalysis

universe u v x

namespace BorelData

variable {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  {B : BorelData H} {U : Type x} [AddCommGroup U] [Module ℂ U] {ρ : Representation ℂ H U}
  {V W : SmoothRep.{0,v,v} ℂ H} {χ : B.UnramifiedCharacter} {S : Finset B.W}
  {T : TorusCoordinates B} {R : RootData T}

/-- The expected spherical trace at every principal series embedding. -/
def HasSphericalValue (B : BorelData H) (ρ : Representation ℂ H U)
    (a : (B.borel.M →* ℂˣ) → ℂ) (z : ℂ) : Prop := by
  classical
  exact ∀ (χ : B.UnramifiedCharacter) (i : ρ.IntertwiningMap (B.principalSeries χ).representation),
    Function.Injective i → z = if Nontrivial (fixedVectors ρ B.level.subgroup) then
      a χ.toMonoidHom else 0

theorem HasSphericalValue.eq_of_label {a : (B.borel.M →* ℂˣ) → ℂ} {z : ℂ}
    (hz : B.HasSphericalValue ρ a z) (hv : Nontrivial (fixedVectors ρ B.level.subgroup))
    (e : ρ.Equiv W.representation) (hirr : W.IsIrreducible)
    (hcomm : ∀ a b : B.borel.M, a * b = b * a) (hw : B.HasWeylWeights χ W S)
    (r : B.WeylRepresentative) (hr : r.classOf ∈ S) : a (χ.weylCharacter r.classOf) = z := by
  have hi := (isSubrepresentation_iff_exists_label hirr hw hcomm (r.translate χ)).mpr
    ⟨r.classOf, hr, rfl⟩
  have hm : B.IsPrincipalSeriesModel (r.translate χ) ρ W := ⟨hirr, hi, ⟨e⟩⟩
  obtain ⟨i, hi⟩ := hm.embedding
  have h := hz _ i hi
  rw [ite_eq_left hv] at h
  exact h.symm

theorem HasSphericalValue.eq_zero {a : (B.borel.M →* ℂˣ) → ℂ} {z : ℂ}
    (hz : B.HasSphericalValue ρ a z) (hv : ¬Nontrivial (fixedVectors ρ B.level.subgroup))
    (hm : B.IsPrincipalSeriesModel χ ρ W) : z = 0 := by
  obtain ⟨i, hi⟩ := hm.embedding
  exact (hz _ i hi).trans (ite_eq_right hv)

/-- A labelled antidominant character forces the existence of a spherical vector. -/
theorem spherical_of_label (hs : SphericalWeightSeparation R)
    (hcomm : ∀ a b : B.borel.M, a * b = b * a) (e : ρ.Equiv W.representation)
    (hirr : W.IsIrreducible) (hw : B.HasWeylWeights χ W S)
    {ψ : B.UnramifiedCharacter} (hψ : R.IsAntidominant ψ)
    {w : B.W} (hwS : w ∈ S) (he : χ.weylCharacter w = ψ.toMonoidHom) :
    Nontrivial (fixedVectors ρ B.level.subgroup) := by
  have hi := (hasInducingWeight_iff hw hcomm ψ).mpr ⟨w, hwS, he⟩
  have hW := hi.isSphericalConstituent hirr hcomm hs hψ
  exact Module.nontrivial_of_finrank_eq_succ
    ((fixedVectorsEquiv e B.level.subgroup).finrank_eq.trans hW.2.2)

/-- Antidominant induction has a unique irreducible subrepresentation up to isomorphism
under the weight separation hypothesis. -/
theorem iso_of_antidominant_embeddings (hs : SphericalWeightSeparation R)
    (hcomm : ∀ a b : B.borel.M, a * b = b * a) (hχ : R.IsAntidominant χ)
    (hV : V.IsIrreducible) (hi : V.IsSubrepresentation (B.principalSeries χ))
    (hW : W.IsIrreducible) (hj : W.IsSubrepresentation (B.principalSeries χ)) :
    Nonempty (V ≅ W) := by
  obtain ⟨X, _, -, -, -, -, hexcl⟩ := hs χ hχ
  have h (Y : SmoothRep.{0,v,v} ℂ H) (hy : Y.IsIrreducible)
      (hi : Y.IsSubrepresentation (B.principalSeries χ)) : Nonempty (Y ≅ X) := by
    by_contra! hn
    obtain ⟨L, hL, hno⟩ := hexcl Y hy hi.isSubquotient hn
    obtain ⟨w, hw, he⟩ := (isSubrepresentation_iff_exists_label hy hL hcomm χ).mp hi
    exact hno L hL w hw he
  obtain ⟨e⟩ := h V hV hi
  obtain ⟨f⟩ := h W hW hj
  exact ⟨e ≪≫ f.symm⟩

variable [T2Space H] [TotallyDisconnectedSpace H] [MeasurableSpace H] [BorelSpace H]

private local instance ordinaryExpansionHaar : B.levelHaar.IsHaarMeasure := by
  unfold levelHaar compactOpenHaar
  infer_instance

/-- The trace formula is independent of the chosen Weyl-labelled filtration. -/
theorem elementary_trace_of_labels (hh : ElementaryTraceWeights R)
    (hρ : IsAdmissible ρ) (hm : B.IsPrincipalSeriesModel χ ρ W)
    (hw : B.HasWeylWeights χ W S) (t : B.borel.M) (ht : IsRegularTorusPoint R t) :
    ∃ h : IsElementarySupport B 1 t,
      Character.distribution B.levelHaar ρ hρ (elementaryTest B h) =
        elementaryFactor R t * ∑ w ∈ S, (χ.weylCharacter w t : ℂ) := by
  have : NonarchimedeanGroup H := nonarchimedeanGroup_of_totallyDisconnected
  obtain ⟨hW, L, hL, htrace⟩ := hh χ W hm.isSubquotient
  obtain ⟨h, he⟩ := htrace t ht
  obtain ⟨e⟩ := hm.2.2
  refine ⟨h, ?_⟩
  rw [Character.distribution_eq_of_equiv _ hρ hW e, he]
  have hsum := (B.trace_jacquet_eq_sum hL t).symm.trans (B.trace_jacquet_eq_sum hw t)
  simp only [MonoidHom.mul_apply, Units.val_mul, ← Finset.mul_sum] at hsum
  exact congrArg (_ * ·) (mul_left_cancel₀ (Units.ne_zero _) hsum)

end BorelData

namespace CyclicBorelAction.NormComparison

variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G} {σ : CyclicBorelAction B}
  {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  {B₀ : BorelData H} (N : σ.NormComparison B₀)
  {T : TorusCoordinates B} {R : RootData T} {T₀ : TorusCoordinates B₀} {R₀ : RootData T₀}
  [T2Space H]

/-- A common Weyl-labelled expansion for all regular elementary tests whose
spherical coefficient sum equals the specified value. -/
def OrdinaryExpansion (R₀ : RootData T₀) (a : (B.borel.M →* ℂˣ) → ℂ)
    (d : SchwartzBruhat H → ℂ) (z : ℂ) : Prop :=
  ∃ (χ : B₀.UnramifiedCharacter) (S : Finset B₀.W),
    (∀ t : B₀.borel.M, IsRegularTorusPoint R₀ t → ∃ h : IsElementarySupport B₀ 1 t,
      d (elementaryTest B₀ h) = elementaryFactor R₀ t * ∑ w ∈ S, (χ.weylCharacter w t : ℂ)) ∧
    ∑ w ∈ S, N.sphericalCoefficient R₀ a ((χ.weylCharacter w).comp N.norm) = z

variable {N} [TotallyDisconnectedSpace H] [MeasurableSpace H] [BorelSpace H]
  {U : Type x} [AddCommGroup U] [Module ℂ U] {ρ : Representation ℂ H U}

private local instance lowerExpansionHaar : B₀.levelHaar.IsHaarMeasure := by
  unfold BorelData.levelHaar BorelData.compactOpenHaar
  infer_instance

/-- If the representation has a principal series model and in the spherical case an
antidominant one, ordinary separation gives an expansion with the required value. -/
theorem CompatibleChambers.ordinaryExpansion (hc : N.CompatibleChambers R₀ R)
    (hh : ElementaryTraceWeights R₀) (hs : SphericalWeightSeparation R₀)
    (hcomm : ∀ a b : B₀.borel.M, a * b = b * a)
    (hρ : IsAdmissible ρ) (hm : ∃ χ W, B₀.IsPrincipalSeriesModel χ ρ W)
    (hanti : Nontrivial (fixedVectors ρ B₀.level.subgroup) → BorelData.HasAntidominantModel R₀ ρ)
    {a : (B.borel.M →* ℂˣ) → ℂ} {z : ℂ}
    (hz : B₀.HasSphericalValue ρ (fun η => a (η.comp N.norm)) z) :
    N.OrdinaryExpansion R₀ a (Character.distribution B₀.levelHaar ρ hρ) z := by
  by_cases hv : Nontrivial (fixedVectors ρ B₀.level.subgroup)
  · obtain ⟨χ, V, hχ, hV⟩ := hanti hv
    obtain ⟨W, S, hW, hi, hw, hS, -⟩ := hs χ hχ
    obtain ⟨e⟩ := BorelData.iso_of_antidominant_embeddings hs hcomm hχ hV.1 hV.2.1 hW.1 hi
    obtain ⟨f⟩ := hV.2.2
    let g : ρ.Equiv W.representation := f.trans (SmoothRep.equivOfIso e)
    have hm' : B₀.IsPrincipalSeriesModel χ ρ W := ⟨hW.1, hi, ⟨g⟩⟩
    refine ⟨χ, S, BorelData.elementary_trace_of_labels hh hρ hm' hw, hc.sum_lower hχ hS ?_⟩
    intro w hw'
    obtain ⟨r, rfl⟩ := hc.reps w
    exact hz.eq_of_label hv g hW.1 hcomm hw r (hS hw')
  obtain ⟨χ, W, hW⟩ := hm
  obtain ⟨_, S, hw, -⟩ := hh χ W hW.isSubquotient
  refine ⟨χ, S, BorelData.elementary_trace_of_labels hh hρ hW hw, ?_⟩
  rw [hz.eq_zero hv hW]
  refine Finset.sum_eq_zero fun w hw' => ?_
  obtain ⟨r, rfl⟩ := hc.reps w
  by_contra hn
  have hψ := hc.pullback_antidominant (ψ := r.translate χ) (lift_of_coefficient_ne_zero hn)
  exact hv (BorelData.spherical_of_label hs hcomm hW.2.2.some hW.1 hw hψ hw' rfl)

end CyclicBorelAction.NormComparison
end Langlands.BaseChange.Unitary.PrincipalSeries
