import Langlands.Endoscopy.CoTempered.FlagRayEntry
import Langlands.Endoscopy.CoTempered.FlagReflectedEntries
import Langlands.Representation.Smooth.Schur.Proof

/-! # Separating the scalar return from the exchange of radical integrals -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Aubert.General Plancherel Plancherel.StandardIntertwining MeasureTheory
open scoped ComplexConjugate

universe g r
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false

variable {b : ℕ+} {k : ℕ}
local notation "Λ" => Parameters b k
local notation "ρ₀" => reflectedParameters b k
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [MeasurableSpace G] {V : Type r} [AddCommGroup V] [Module ℂ V]
  {K M : Subgroup G} {S : Set (LeviParabolic M)} {P Q : LeviParabolic M}
  {σ : Parameters b k → Representation ℂ M V}
  {R : Parameters b k → LeviParabolic M → LeviParabolic M → ℂ}
attribute [local instance] pairMeasurable FlagLiftProducts.pairBorel
variable {ν : ∀ U W : LeviParabolic M, Measure (WeylQuotient U.N W.N 1)}

/-- Exchange geometry for two specific quotient measures. All measure
identities and Jacobians are independent of the spectral parameters. -/
inductive ExchangeVolumes (K : Subgroup G) (P Q : LeviParabolic M)
    (ξ : Measure (WeylQuotient P.N Q.N 1)) (ξ' : Measure (WeylQuotient Q.N P.N 1)) : Prop where
  | of_exchange [MeasurableSpace M] [BorelSpace M]
      [MeasurableSpace P.N] [BorelSpace P.N] [MeasurableSpace Q.N] [BorelSpace Q.N]
      {Z X Y : Type g} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
      {μM : Measure M} [SFinite μM] [μM.IsMulLeftInvariant] [μM.IsMulRightInvariant]
      {μP : Measure P.N} [SFinite μP] [μP.IsMulLeftInvariant]
      {μQ : Measure Q.N} [SFinite μQ] [μQ.IsMulLeftInvariant] [μQ.IsMulRightInvariant]
      {ν₀ : Measure Z} {ν : Measure X} {ν' : Measure Y} [SFinite ν₀] [SFinite ν] [SFinite ν']
      (r : LeviParabolic.RadicalExchange K P Q μM μP μQ ν₀ ν ν' ξ ξ')

/-- A meromorphic entry with the given integral on some nonempty open set. -/
def IntegralEntry (K : Subgroup G) (P Q : LeviParabolic M) (σ : Λ → Representation ℂ M V)
    (ξ : Measure (WeylQuotient P.N Q.N 1))
    (T : ∀ z, (P.toParabolic.ind (σ z)).IntertwiningMap (Q.toParabolic.ind (σ z))) : Prop :=
  MeromorphicPair K P Q σ T ∧ ∃ U : Set Λ, IsOpen U ∧ U.Nonempty ∧
    ∀ z ∈ U, P.Realizes Q (σ z) ξ (T z)

/-- Local raw scalar calculation. The two integral formulas and the
scalar identity may use three unrelated open sets. -/
structure WallReturn (K : Subgroup G) (P Q : LeviParabolic M) (σ : Λ → Representation ℂ M V)
    (ν : ∀ U W : LeviParabolic M, Measure (WeylQuotient U.N W.N 1))
    (R : Λ → LeviParabolic M → LeviParabolic M → ℂ) where
  forward : ∀ z, (P.toParabolic.ind (σ z)).IntertwiningMap (Q.toParabolic.ind (σ z))
  backward : ∀ z, (Q.toParabolic.ind (σ z)).IntertwiningMap (P.toParabolic.ind (σ z))
  direct : IntegralEntry K P Q σ (ν P Q) forward
  reverse : IntegralEntry K Q P σ (ν Q P) backward
  product : ∃ U : Set Λ, IsOpen U ∧ U.Nonempty ∧ ∀ z ∈ U,
    ∀ x, backward z (forward z x) = (R z Q P * R z P Q) • x

namespace WallReturn

omit [MeasurableSpace G] in
/-- On irreducible admissible fibers one normalized matrix coefficient
of the round trip determines the scalar. -/
theorem of_coefficient
    {f : ∀ z, (P.toParabolic.ind (σ z)).IntertwiningMap (Q.toParabolic.ind (σ z))}
    {g : ∀ z, (Q.toParabolic.ind (σ z)).IntertwiningMap (P.toParabolic.ind (σ z))}
    (hf : IntegralEntry K P Q σ (ν P Q) f) (hg : IntegralEntry K Q P σ (ν Q P) g)
    {U : Set Λ} (ho : IsOpen U) (hu : U.Nonempty)
    (ha : ∀ z ∈ U, IsAdmissible (P.toParabolic.ind (σ z)))
    (hi : ∀ z ∈ U, (P.toParabolic.ind (σ z)).IsIrreducible)
    (test : ∀ z ∈ U, ∃ x, ∃ L : P.toParabolic.sections (σ z) →ₗ[ℂ] ℂ,
      L x = 1 ∧ L (g z (f z x)) = R z Q P * R z P Q) :
    Nonempty (WallReturn K P Q σ ν R) := by
  refine ⟨f,g,hf,hg,U,ho,hu,?_⟩
  intro z hz
  obtain ⟨x,L,hx,hL⟩ := test z hz
  obtain ⟨c,hc,_⟩ := admissibleSchur_scalarEndomorphism _ (ha z hz) (hi z hz) ((g z).comp (f z))
  have he (v) : g z (f z v) = c • v := DFunLike.congr_fun hc v
  rw [he, map_smul, hx, smul_eq_mul, mul_one] at hL
  rw [← hL]
  exact he

variable (D : Valuations M b k) (π : Representation ℂ M V)
  (ht : σ = unramifiedTwist π D.H D.q) (hs : IsSmooth π) (hc : IsClosed (M : Set G))
  (hp : P.HeightData K D.H) (hq : Q.HeightData K D.H)

omit [MeasurableSpace G] in
include ht hs hc hp hq in
private theorem same
    {f g : ∀ z, (P.toParabolic.ind (σ z)).IntertwiningMap (Q.toParabolic.ind (σ z))}
    {ξ : Measure (WeylQuotient P.N Q.N 1)}
    (hf : IntegralEntry K P Q σ ξ f) (hg : IntegralEntry K P Q σ ξ g) :
    OffZeros (fun z => f z = g z) := by
  obtain ⟨mf,U,ou,hu,hU⟩ := hf
  obtain ⟨mg,W,ow,hw,hW⟩ := hg
  exact MeromorphicPair.agree_twists (P := P) (Q := Q) (I := f) (J := g) (μ := ξ)
    D π ht hs hc hp.isOpen hp.iwasawa hq.iwasawa hp.trivial mf mg ou hu ow hw hU hW

include ht hs hc hp hq in
/-- The scalar calculation transfers to the paired entries by uniqueness,
with no intersection condition on the regions used to compute the scalar. -/
theorem wallEntry (T : WallReturn K P Q σ ν R)
    (exch : ExchangeVolumes K P Q (ν P Q) (ν Q P)) (path : ℕ → Λ)
    (hf : Series.MixedEntryAlong K P Q σ (ν P Q) path)
    (hg : Series.MixedEntryAlong K Q P σ (ν Q P) (fun n => ρ₀ (path n))) :
    Nonempty (WallEntry K P Q σ ν R) := by
  obtain ⟨f,mf,U,ou,tu,hU⟩ := hf
  obtain ⟨g,mg,W,ow,tw,hW⟩ := hg
  obtain ⟨n,hn,hn'⟩ := (tu.and tw).exists
  refine ⟨f,g,mf,mg,?_,?_⟩
  · refine ⟨U ∩ (ρ₀ ⁻¹' W),ou.inter (ow.preimage (ρ₀).continuous),⟨path n,hn,hn'⟩,?_⟩
    intro z hz
    have a := hU z hz.1
    have b' := hW _ hz.2
    cases exch with
    | of_exchange r => exact ⟨a,b',.of_exchange r a b'⟩
  · have a := same D π ht hs hc hp hq (f := f) ⟨mf,U,ou,⟨_,hn⟩,hU⟩ T.direct
    have b' := same D π ht hs hc hq hp (f := g) ⟨mg,W,ow,⟨_,hn'⟩,hW⟩ T.reverse
    obtain ⟨Y,oy,dy,hY⟩ := (a.and b').denseOpen
    obtain ⟨Z,oz,nz,hZ⟩ := T.product
    refine ⟨Z ∩ Y,oz.inter oy,dense_iff_inter_open.mp dy Z oz nz,?_⟩
    intro z hz
    obtain ⟨e,e'⟩ := hY z hz.2
    rw [e,e']
    exact hZ z hz.1

end WallReturn
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
