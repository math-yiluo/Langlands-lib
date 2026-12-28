import Langlands.Stabilization.Ordinary.Spectral.RadiusIdentity
import Langlands.Stabilization.Spectral.Examples.SL2Packet

/-! # The SL₂ component character at a single imaginary radius -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 240000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete Langlands.Stabilization.Spectral
open Langlands.Stabilization.Spectral.Examples

namespace Langlands.Stabilization.Ordinary.Spectral.FixedRadius

universe v w v' w' u

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
  {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram : Finset (FinitePlace F)} {I : Type w}
  {S : AdelicSpectrum.{v,w} D K ram I} {N : AdelicSpectralNorms D}
  {B : AdelicEndoscopicFamily.{v,w,v',w',u} S} {d : I → ℂ} {t : ℝ}
  {V : Finset (FinitePlace F)} {ν : CanonicalInfinitesimalCharacter F G D.smooth}
  {c : K.Character V} (X : SL2Packet B ν c)

/-- The component-character average on the packet, scaled by the distinguished
multiplicity and extended by zero to the ambient spectrum. -/
def packetAverage : I → ℂ :=
  X.members.indicator fun i => (X.d : ℂ) / Fintype.card X.C * ∑ x, (X.pairing i x : ℂ)

omit [IsAffineHom G.X.hom] in
private theorem member_part (a : I → ℂ) {i : I} (hi : i ∈ X.members) :
    S.part a V ν c i = a i := by
  obtain ⟨hc, hν⟩ := X.labels i hi
  simp [AdelicSpectrum.part, AdelicSpectrum.infinitesimalPart, hc, hν]

/-- The only radius tested for the original family is the one containing this packet.
The auxiliary transferred family supplies the complete pair identity. -/
theorem Identity.packet (hi : Identity B N d t) (h : B.Inputs N) (hd : S.IsSemiFinite N d)
    (peaks : S.AdmitsPeaks N Set.univ) (hV : ram ⊆ V) (hν : N.imaginarySize ν = t)
    (ll : SL2PacketStatement.{v,w,v',w',u})
    (base : ∃ k ∈ X.members, X.pairing k = 1 ∧ d k = X.d) :
    (∀ j ∈ B.E V, j ≠ X.data 1 → B.weight j = 1/4) ∧
    ∀ i ∈ X.members,
      (B.source (X.data 1)).transferredPart V ν c i = (X.d : ℂ) / Fintype.card X.C ∧
      d i = packetAverage X i ∧ d i = if X.pairing i = 1 then (X.d : ℂ) else 0 := by
  have hb : B.SpectralIdentity B.coefficients :=
    fun W hW => ((adelicDiscreteDecomposition B N h).2.2.1 W hW).1
  have he (i : I) (hm : i ∈ X.members) : S.part B.coefficients V ν c i = d i := by
    rw [hb V hV ν c, ← hi.at_pair h hd peaks V hV ν hν c, member_part X d hm]
  obtain ⟨k, hk, hk₁, hk₂⟩ := base
  obtain ⟨hw, hp⟩ := ll X B.coefficients hb hV ⟨k, hk, hk₁, (he k hk).trans hk₂⟩
  refine ⟨hw, fun i hm => ?_⟩
  rw [← he i hm, packetAverage, Set.indicator_of_mem hm]
  exact hp i hm

/-- When the ordinary coefficients count occurrences on the packet, the result
is an equality in the natural numbers, including the absent members. -/
theorem Identity.multiplicity (hi : Identity B N d t) (h : B.Inputs N) (hd : S.IsSemiFinite N d)
    (peaks : S.AdmitsPeaks N Set.univ) (hV : ram ⊆ V) (hν : N.imaginarySize ν = t)
    (ll : SL2PacketStatement.{v,w,v',w',u}) (m : I → ℕ)
    (counts : ∀ i ∈ X.members, d i = m i)
    (base : ∃ k ∈ X.members, X.pairing k = 1 ∧ m k = X.d) :
    ∀ i ∈ X.members, m i = if X.pairing i = 1 then X.d else 0 := by
  obtain ⟨k, hk, hk₁, hk₂⟩ := base
  have hp := hi.packet X h hd peaks hV hν ll
    ⟨k, hk, hk₁, by rw [counts k hk, hk₂]⟩
  intro i hm
  have he := (hp.2 i hm).2.2
  rw [counts i hm] at he
  split <;> rename_i hs <;> simp only [hs, ↓reduceIte] at he <;> exact_mod_cast he

/-- The averaged contribution has finite support on each test even when the
ambient packet is indexed by an infinite set. -/
theorem packet_trace (hd : S.IsSemiFinite N d)
    (hp : ∀ i ∈ X.members, d i = packetAverage X i) (f : D.Test) :
    (Function.support (fun i => packetAverage X i * (S.rep i).character f)).Finite ∧
    HasSum (fun i => packetAverage X i * (S.rep i).character f)
      (S.trace (X.members.indicator d) f) := by
  have he : packetAverage X = X.members.indicator d := by
    funext i
    by_cases hm : i ∈ X.members
    · rw [Set.indicator_of_mem hm, hp i hm]
    · simp [packetAverage, hm]
  rw [he]
  obtain ⟨T, ht⟩ := (adelicTestTypes D K).2.1 f
  have hs : (Function.support (fun i => X.members.indicator d i * (S.rep i).character f)).Finite := by
    apply (hd.finite_at_types ν T).subset
    intro i hi
    obtain ⟨hv, hχ⟩ := mul_ne_zero_iff.mp (Function.mem_support.mp hi)
    obtain ⟨hm, hz⟩ := Set.indicator_apply_ne_zero.mp hv
    exact ⟨hz, (X.labels i hm).2, f, ht, hχ⟩
  rw [S.trace_of_single_label (ν := ν) (fun i hi =>
    (X.labels i (Set.indicator_apply_ne_zero.mp hi).1).2)]
  exact ⟨hs, (summable_of_hasFiniteSupport hs).hasSum⟩

end Langlands.Stabilization.Ordinary.Spectral.FixedRadius
