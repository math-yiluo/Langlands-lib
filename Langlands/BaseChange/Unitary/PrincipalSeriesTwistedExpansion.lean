import Langlands.BaseChange.Unitary.PrincipalSeriesCyclicModel
import Langlands.BaseChange.Unitary.PrincipalSeriesOrdinaryExpansion

/-! # Twisted elementary expansions with the spherical coefficient -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.PrincipalSeries.CyclicBorelAction.NormComparison

open MeasureTheory Langlands.HarmonicAnalysis
open Langlands.Shimura (CompactOpenLevel)

universe u v x

variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G} {σ : CyclicBorelAction B}
  {H : Type v} [Group H] [TopologicalSpace H] {B₀ : BorelData H} (N : σ.NormComparison B₀)
  {T : TorusCoordinates B} {R : RootData T} {T₀ : TorusCoordinates B₀} {R₀ : RootData T₀}
  [T2Space G]

/-- The twisted trace is a sum over fixed characters on all regular points with
regular norm. Evaluating with the spherical coefficient gives the specified value. -/
def TwistedExpansion (R : RootData T) (R₀ : RootData T₀) (a : (B.borel.M →* ℂˣ) → ℂ)
    (d : SchwartzBruhat G → ℂ) (z : ℂ) : Prop :=
  ∃ (χ : B₀.UnramifiedCharacter) (S : Finset B.W) (b : (B.borel.M →* ℂˣ) → ℂ),
    (∀ t : B.borel.M, IsRegularTorusPoint R t → IsRegularTorusPoint R₀ (N.norm t) →
      ∃ h : IsElementarySupport B σ.automorphism t,
        d (elementaryTest B h) = elementaryFactor R₀ (N.norm t) *
          ∑ η ∈ N.fixedJacquetCharacters χ S, b η * (η t : ℂ)) ∧
    ∑ η ∈ N.fixedJacquetCharacters χ S, b η * N.sphericalCoefficient R₀ a η = z

variable {N} [NonarchimedeanGroup G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] {U : Type x} [AddCommGroup U] [Module ℂ U]
  {ρ : Representation ℂ G U} {a : (B.borel.M →* ℂˣ) → ℂ} {z : ℂ}

private local instance upperExpansionHaar : B.levelHaar.IsHaarMeasure := by
  unfold BorelData.levelHaar BorelData.compactOpenHaar
  infer_instance

private theorem expansion_of_weights {V : SmoothRep.{0,u,u} ℂ G}
    (A : σ.Generator ρ) (hρ : IsAdmissible ρ) (e : ρ.Equiv V.representation)
    (J : σ.Intertwiner V) (he : ∀ v, e (A.op v) = J.equiv (e v))
    {χ : B₀.UnramifiedCharacter} {S : Finset B.W} {b : (B.borel.M →* ℂˣ) → ℂ}
    (ht : N.HasTwistedTraceWeights R R₀ χ J S b)
    (hz : ∑ η ∈ N.fixedJacquetCharacters χ S, b η * N.sphericalCoefficient R₀ a η = z) :
    N.TwistedExpansion R R₀ a (twistedDistribution B.levelHaar ρ hρ A.op.toLinearMap) z := by
  obtain ⟨-, -, _, hV, -, -, hd⟩ := ht
  rw [A.trace_eq e _ hρ hV J he]
  exact ⟨χ, S, b, hd, hz⟩

/-- In the spherical case use the normalized action on the separated constituent. -/
theorem CompatibleChambers.twistedExpansion_spherical [Finite B₀.W]
    (hc : N.CompatibleChambers R₀ R) (hs : SphericalWeightSeparation R)
    (ht : N.TwistedSphericalSeparation R R₀)
    (hcomm : ∀ a b : B.borel.M, a * b = b * a)
    (hreps : ∀ w : B.W, ∃ r : B.WeylRepresentative, r.classOf = w)
    (A : σ.Generator ρ) (hρ : IsAdmissible ρ) (hirr : ρ.IsIrreducible)
    (hA : ∀ v ∈ fixedVectors ρ B.level.subgroup, A.op v = v)
    (hv : Nontrivial (fixedVectors ρ B.level.subgroup))
    {χ : B₀.UnramifiedCharacter} (hχ : R₀.IsAntidominant χ)
    {V : SmoothRep.{0,u,u} ℂ G} (hm : B.IsPrincipalSeriesModel (N.pullback χ) ρ V)
    (hz : B.HasSphericalValue ρ a z) :
    N.TwistedExpansion R R₀ a (twistedDistribution B.levelHaar ρ hρ A.op.toLinearMap) z := by
  have hψ := hc.pull _ hχ
  obtain ⟨_, -, -, -, -, -, hsep⟩ := ht χ
  obtain ⟨W, J, S, b, i, hW, hi, -, hJ, hw, hS, hb, -⟩ := hsep hψ
  obtain ⟨e⟩ := BorelData.iso_of_antidominant_embeddings hs hcomm hψ hm.1 hm.2.1 hW.1 ⟨i, hi⟩
  let f := hm.2.2.some.trans (SmoothRep.equivOfIso e)
  refine expansion_of_weights A hρ f J (A.congr_of_fixed f hirr hv hA J hJ) hw
    (hc.sum_upper hχ hS ?_ hb)
  intro w hw'
  obtain ⟨r, rfl⟩ := hreps w
  exact hz.eq_of_label hv f hW.1 hcomm hw.1 r (hS hw')

omit [T2Space G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- An irreducible model admitting an embedding has Weyl weights relative to a norm
pullback, even if it admits no embedding at that pullback. -/
theorem exists_pullback_labels
    (hcomm : ∀ a b : B.borel.M, a * b = b * a) (hc : Continuous σ.automorphism)
    (hdesc : ∀ (η : B.UnramifiedCharacter) (x : B.W),
      η.toMonoidHom.comp σ.torusAutomorphism.toMonoidHom = η.weylCharacter x →
      ∃ χ w, η.weylCharacter w = (N.pullback χ).toMonoidHom)
    {V : SmoothRep.{0,u,u} ℂ G} (J : σ.Intertwiner V) (hirr : V.IsIrreducible)
    {η : B.UnramifiedCharacter} (hi : V.IsSubrepresentation (B.principalSeries η))
    {S : Finset B.W} (hw : B.HasWeylWeights η V S) :
    ∃ (χ : B₀.UnramifiedCharacter) (L : Finset B.W), B.HasWeylWeights (N.pullback χ) V L := by
  let ψ : B.UnramifiedCharacter :=
    { toMonoidHom := η.toMonoidHom.comp σ.torusAutomorphism.toMonoidHom
      trivial_on_level := fun t ht => η.trivial_on_level ((σ.preserves_level t).mpr ht) }
  have he := J.hasInducingWeight hc η ψ rfl
    ((BorelData.isSubrepresentation_iff_hasInducingWeight hirr _).mp hi)
  obtain ⟨x, -, hx⟩ := (BorelData.hasInducingWeight_iff hw hcomm ψ).mp he
  obtain ⟨χ, w, hw'⟩ := hdesc η x hx.symm
  exact ⟨χ, hw.relabel hw'⟩

/-- Without level invariants every character with a nonzero spherical coefficient
would force an impossible antidominant embedding. -/
theorem CompatibleChambers.twistedExpansion_nonspherical
    (hc : N.CompatibleChambers R₀ R) (hs : SphericalWeightSeparation R)
    (hh : ElementaryTraceWeights R)
    (hcomm : ∀ a ∈ B.borel.M, ∀ b ∈ B.borel.M, a * b = b * a)
    (hcont : Continuous σ.automorphism)
    (hlevel : ∀ t : B.borel.M, IsRegularTorusPoint R t → IsRegularTorusPoint R₀ (N.norm t) →
      ∃ (L : CompactOpenLevel G) (Nbar : Subgroup G),
        Jacquet.IsElementaryTraceLevel B.level L B.borel.U B.borel.M Nbar t σ.automorphism ∧
        (∀ g, σ.automorphism g ∈ L.subgroup ↔ g ∈ L.subgroup) ∧
        (∀ g, σ.automorphism g ∈ Nbar ↔ g ∈ Nbar))
    (hdens : ∀ t : B.borel.M,
      Jacquet.elementaryTraceDensity B.borel.U B.borel.M B.borel.closed_U B.borel.normalizes t *
        (B.borel.halfModulus t : ℂ) = elementaryFactor R₀ (N.norm t))
    (hdesc : ∀ (η : B.UnramifiedCharacter) (x : B.W),
      η.toMonoidHom.comp σ.torusAutomorphism.toMonoidHom = η.weylCharacter x →
      ∃ χ w, η.weylCharacter w = (N.pullback χ).toMonoidHom)
    (A : σ.Generator ρ) (hρ : IsAdmissible ρ)
    (hv : ¬Nontrivial (fixedVectors ρ B.level.subgroup))
    {η : B.UnramifiedCharacter} {V : SmoothRep.{0,u,u} ℂ G} (hm : B.IsPrincipalSeriesModel η ρ V)
    (hz : B.HasSphericalValue ρ a z) :
    N.TwistedExpansion R R₀ a (twistedDistribution B.levelHaar ρ hρ A.op.toLinearMap) z := by
  classical
  have hM (x y : B.borel.M) : x * y = y * x := Subtype.ext (hcomm _ x.2 _ y.2)
  obtain ⟨hV, S, hS, -⟩ := hh η V hm.isSubquotient
  let e := hm.2.2.some
  obtain ⟨χ, L, hL⟩ := exists_pullback_labels hM hcont hdesc (A.transport e) hm.1 hm.2.1 hS
  have hδ : ∀ s, B.borel.halfModulus (σ.torusAutomorphism s) = B.borel.halfModulus s :=
    halfModulus_map (B := B) σ.automorphism hcont (continuous_automorphism_symm σ hcont)
      σ.preserves_radical σ.preserves_torus
  have ht := N.hasTwistedTraceWeights_of_hasWeylWeights R R₀ hcomm hcont hlevel hdens hδ
    hL hV (A.transport e)
  refine expansion_of_weights A hρ e _ (fun v => (A.transport_apply e v).symm) ht ?_
  rw [hz.eq_zero hv hm]
  refine Finset.sum_eq_zero fun ξ hξ => ?_
  apply mul_eq_zero.mpr
  right
  by_contra hn
  obtain ⟨θ, hθ, he⟩ := lift_of_coefficient_ne_zero hn
  obtain ⟨w, hw, hw'⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hξ).1
  exact hv (BorelData.spherical_of_label hs hM e hm.1 hL (hc.pull _ hθ) hw (hw'.trans he.symm))

end Langlands.BaseChange.Unitary.PrincipalSeries.CyclicBorelAction.NormComparison
