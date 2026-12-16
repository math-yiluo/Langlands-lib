import Langlands.Covering.KazhdanPatterson.KPLeviCoefficientSupport
import Langlands.Global.AdelicBlockDeterminantCharacter
import Langlands.Group.GL.ParabolicQuotient

/-! # Centralizers in the block norm-one group for semisimple descent -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Matrix.GeneralLinearGroup (map)
open _root_.Algebra Global NumberField AdelicBlockDeterminantCharacter
open private map_leviEmbedding from Langlands.Global.AdelicBlockParabolic
attribute [local instance] trivialCoefficientAction

variable {r n : ℕ} {c : ℤ} (B : BlockShape r)

section Algebra
variable {F : Type} [Field F] [CharZero F] [NeZero n]
  {R : Type*} [CommRing R] [Algebra F R]

/-- The power has the same centralizer inside the Levi over any commutative
scalar extension. Different blocks can use different recovering polynomials. -/
theorem KPPrimaryLevi.commute_map_pow_iff (hζ : (primitiveRoots n F).Nonempty)
    (h1 : KPMezoAssumptionOne n r c) {x : B.Levi F} (hx : KPPrimaryLevi B x)
    {g : GeneralLinear r R} (hg : g ∈ B.leviSubgroup R) :
    Commute g (map (algebraMap F R) (B.leviEmbedding F (x ^ n))) ↔
      Commute g (map (algebraMap F R) (B.leviEmbedding F x)) := by
  obtain ⟨y, rfl⟩ := hg
  rw [map_leviEmbedding, map_leviEmbedding, commute_map_iff (B.leviEmbedding_injective R),
    commute_map_iff (B.leviEmbedding_injective R)]
  constructor
  · intro h
    funext i
    let f : Matrix (Fin (B.size i)) (Fin (B.size i)) F →ₐ[F]
        Matrix (Fin (B.size i)) (Fin (B.size i)) R := (Algebra.ofId F R).mapMatrix
    have hm : f (x i).val ∈ F[f (x i ^ n).val] := by
      rw [← AlgHom.map_adjoin_singleton]
      exact ⟨_, (hx i).mem_power_adjoin (B.positive i) hζ (h1.block B i), rfl⟩
    exact Units.ext (commute_of_mem_adjoin_singleton_of_commute hm
      (show Commute (y i).val (f (x i ^ n).val) from congrArg Units.val (congrFun h.eq i))).eq
  · intro h
    have he (i : Fin B.length) : map (algebraMap F R) ((x ^ n) i) =
        (map (algebraMap F R) (x i)) ^ n := map_pow _ _ _
    rw [funext he]
    exact h.pow_right n

end Algebra

section NormOne
variable (K : Type) [Field K] [NumberField K]
local notation "A" => AdeleRing (𝓞 K) K

/-- The determinant has adelic norm one on every diagonal block. -/
def kpLeviNormOne : Subgroup (AdelicGL K r) :=
  (⨅ i, (blockDeterminantNorm K B i).toMonoidHom.ker).map (B.leviEmbedding A)

theorem kpLeviNormOne_le : kpLeviNormOne B K ≤ B.leviSubgroup A := by
  rintro _ ⟨y, _, rfl⟩
  exact ⟨y, rfl⟩

theorem kpLeviNormOne_closed : IsClosed (kpLeviNormOne B K : Set (AdelicGL K r)) := by
  let : T2Space A := adeles_t2Space K
  have hi : Topology.IsClosedEmbedding (B.leviEmbedding A) :=
    (B.isClosed_leviSubgroup A).isClosedEmbedding_subtypeVal.comp
      (B.leviEquivContinuous A).toHomeomorph.isClosedEmbedding
  rw [kpLeviNormOne, Subgroup.coe_map]
  apply hi.isClosedMap
  rw [Subgroup.coe_iInf]
  exact isClosed_iInter fun i => isClosed_eq (blockDeterminantNorm K B i).continuous continuous_const

theorem kpLeviNormOne_rational (x : B.Levi K) :
    AdelicGL.rational K r (B.leviEmbedding K x) ∈ kpLeviNormOne B K := by
  refine ⟨rationalLevi K B x, Subgroup.mem_iInf.mpr (fun i => ?_), ?_⟩
  · exact determinantNorm_rational K (B.size i) (x i)
  · exact (map_leviEmbedding B (algebraMap K A) x).symm

end NormOne

variable {K : Type} [Field K] [NumberField K]
local notation "R" => AdelicGL.rational K r
local notation "L" => B.leviEmbedding K

/-- The ordinary group used for the semisimple part of a rational Levi element. -/
def kpLeviCoefficientCentralizer (x : B.Levi K) : Subgroup (AdelicGL K r) :=
  kpLeviNormOne B K ⊓ Subgroup.centralizer {R (L (kpLeviSemisimple B x))}

theorem kpLeviCoefficientCentralizer_closed (x : B.Levi K) :
    IsClosed (kpLeviCoefficientCentralizer B x : Set (AdelicGL K r)) := by
  let : T2Space (AdeleRing (𝓞 K) K) := adeles_t2Space K
  apply (kpLeviNormOne_closed B K).inter
  let s := R (L (kpLeviSemisimple B x))
  have he : (Subgroup.centralizer {s} : Set (AdelicGL K r)) = {y | y * s = s * y} :=
    Set.ext fun _ => Subgroup.mem_centralizer_singleton_iff
  exact he.symm ▸ isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)

theorem kpLeviCoefficientCentralizer_pow [NeZero n] (hζ : (primitiveRoots n K).Nonempty)
    (h1 : KPMezoAssumptionOne n r c) {x : B.Levi K} (hx : KPPrimaryLevi B x) :
    kpLeviCoefficientCentralizer B (x ^ n) = kpLeviCoefficientCentralizer B x := by
  ext y
  simp only [kpLeviCoefficientCentralizer, Subgroup.mem_inf, kpLeviSemisimple_pow,
    Subgroup.mem_centralizer_singleton_iff]
  exact and_congr_right fun hy => KPPrimaryLevi.commute_map_pow_iff B hζ h1
    (x := kpLeviSemisimple B x) (fun i => (hx i).semisimple) (kpLeviNormOne_le B K hy)

namespace KPTraceCoverData
variable [NeZero n] {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ r c)
local notation "P" => kpNumberFieldAdelicProjection C.datum
local notation "hρ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor

/-- Centralize the rational lift itself in the preimage of the block norm-one group. -/
def coefficientCentralizer (x : B.Levi K) : Subgroup C.datum.cocycle.Extension :=
  (kpLeviNormOne B K).comap P ⊓ Subgroup.centralizer {C.rationalLift (L (kpLeviSemisimple B x))}

theorem coefficientCentralizer_pow (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    {x : B.Levi K} (hx : KPPrimaryLevi B x) :
    C.coefficientCentralizer B (x ^ n) = (kpLeviCoefficientCentralizer B x).comap P := by
  have hg := (C.goodLevi_iff_pow B hr h1 (kpLeviSemisimple B (x ^ n))).mpr
    ⟨kpLeviSemisimple B x, (kpLeviSemisimple_pow B x n).symm⟩
  rw [← kpLeviCoefficientCentralizer_pow B hζ h1 hx]
  ext y
  simp only [coefficientCentralizer, kpLeviCoefficientCentralizer, Subgroup.mem_inf,
    Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff]
  apply and_congr_right
  intro hy
  rw [← hρ]
  exact ⟨fun h => (show Commute y _ from h).map P, hg y (kpLeviNormOne_le B K hy)⟩

theorem coefficientCentralizer_rational_map (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    {x : B.Levi K} (hx : KPPrimaryLevi B x) :
    (C.rationalLift.range ⊓ C.coefficientCentralizer B (x ^ n)).map P =
      (R).range ⊓ kpLeviCoefficientCentralizer B x := by
  rw [C.coefficientCentralizer_pow B hr h1 hx]
  ext y
  constructor
  · rintro ⟨z, ⟨⟨g, rfl⟩, hz⟩, rfl⟩
    exact ⟨⟨g, (hρ g).symm⟩, hz⟩
  · rintro ⟨⟨g, rfl⟩, hg⟩
    refine ⟨C.rationalLift g, ⟨⟨g, rfl⟩, ?_⟩, hρ g⟩
    change P (C.rationalLift g) ∈ kpLeviCoefficientCentralizer B x
    rw [hρ]
    exact hg

end KPTraceCoverData
end Langlands.KazhdanPatterson
