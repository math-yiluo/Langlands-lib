import Langlands.Covering.KazhdanPatterson.KPLeviAdelicParabolic
import Langlands.Covering.KazhdanPatterson.KPMetaplecticForms
import Langlands.Covering.GenuineBorelUnipotentSplitting

/-! # The split radical and Levi decomposition of the adelic cover -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 480000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson.KPTraceCoverData
open GeneralLinear ClosedSemidirect
section Ring
variable {d : ℕ} (B : BlockShape d) {R : Type} [CommRing R]

private theorem radical_le_upper : B.unipotentSubgroup R ≤ upperUnipotent d R := by
  intro g hg
  obtain ⟨hp,hd⟩ := (B.mem_unipotentSubgroup_iff R g).mp hg
  constructor
  · intro i j h
    obtain ⟨⟨k,a⟩,rfl⟩ := B.indexEquiv.surjective i
    obtain ⟨⟨l,b⟩,rfl⟩ := B.indexEquiv.surjective j
    change B.index l b < B.index k a at h
    rcases lt_trichotomy l k with hl|rfl|hk
    · exact (B.mem_parabolic_iff R g).mp hp k l a b hl
    · have hba := (Geometric.index_strictMono B l).lt_iff_lt.mp h
      change g (B.index l a) (B.index l b) = 0
      simpa [hba.ne.symm] using hd l a b
    · exact ((B.index_lt_index_of_block_lt hk a b).not_gt h).elim
  · intro i
    obtain ⟨⟨k,a⟩,rfl⟩ := B.indexEquiv.surjective i
    change g (B.index k a) (B.index k a) = 1
    simpa using hd k a a

variable [TopologicalSpace R] [IsTopologicalRing R]

/-- Roots in the upper unitriangular group preserve the block radical when
the exponent is a unit in the base ring. -/
theorem radical_pow_surjective (n : ℕ) (hn : IsUnit (n : R)) :
    Function.Surjective fun x : B.unipotentSubgroup R => x ^ n := by
  intro x
  obtain ⟨y,hy⟩ := (upperUnipotentUnitPowerHomeomorph (n := d) n hn).surjective
    ⟨x.val,radical_le_upper B x.property⟩
  have he : y.val ^ n = x.val := congrArg Subtype.val hy
  let p : B.parabolic R := ⟨y.val,B.mem_parabolic_of_isUpperTriangular _ y.property.1⟩
  have hp : (B.leviProjection R p) ^ n = 1 := by
    rw [← map_pow]
    change p ^ n ∈ B.unipotentRadical R
    apply (B.mem_unipotentRadical_iff R _).mpr
    intro i a b
    change (y.val ^ n) (B.index i a) (B.index i b) = _
    rw [he]
    exact ((B.mem_unipotentSubgroup_iff R _).mp x.property).2 i a b
  have hm : B.leviProjection R p = 1 := by
    funext i
    let z : upperUnipotent (B.size i) R := ⟨B.leviProjection R p i, by
      constructor
      · intro a b hab
        rw [B.leviProjection_apply]
        exact y.property.1 (Geometric.index_strictMono B i hab)
      · intro a
        rw [B.leviProjection_apply]
        exact y.property.2 (B.index i a)⟩
    have hz : z ^ n = 1 := Subtype.ext (congrFun hp i)
    have hz' : z = 1 := (upperUnipotentUnitPowerHomeomorph n hn).injective
      (hz.trans (one_pow n).symm)
    exact congrArg Subtype.val hz'
  exact ⟨⟨y.val,⟨p,hm,rfl⟩⟩,Subtype.ext he⟩

private def linearTriple [T2Space R] : Triple (GeneralLinear d R) where
  M := B.leviSubgroup R
  U := B.unipotentSubgroup R
  P := B.parabolic R
  closed_M := B.isClosed_leviSubgroup R
  closed_U := B.isClosed_unipotentSubgroup R
  closed_P := B.isClosed_parabolic R
  normalizes := B.leviSubgroup_le_normalizer_unipotentSubgroup R
  intersection := B.leviSubgroup_inf_unipotentSubgroup R
  product_eq := B.parabolic_eq_levi_mul_unipotent R
end Ring

open GeneralLinear NumberField IsDedekindDomain KTheory Global Covering.GenuineAutomorphic
open GlobalClassFieldTheory.Reciprocity PrimitiveAdelicHeight KPArchRadial
open _root_.MeasureTheory.Measure
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} {r : ℕ} (C : KPTraceCoverData hζ (r+1) c)
  (B : BlockShape (r+1))
local notation "G" => C.datum.cocycle.Extension
local notation "q" => kpNumberFieldAdelicProjection C.datum
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace G := C.datum.adelicTopology
private local instance : IsTopologicalGroup G := C.datum.adelic_isTopologicalGroup C.levels
private local instance : T2Space (Adeles K) := adeles_t2Space K
private local instance : T2Space (AdelicGL K (r+1)) := adelicGL_t2Space K (r+1)
local notation "cov" => adelicProjection_cover C.datum C.levels C.proj
private local instance : T2Space G := (cov).t2Space
private local instance : LocallyCompactSpace G := (cov).locallyCompactSpace

local notation "hc" => kpNumberFieldAdelicProjection_ker_le_center C.datum
local notation "hk" => kpNumberFieldAdelicProjection_ker_pow C.datum (fun a => Subtype.ext a.property)
local notation "hs" => kpNumberFieldAdelicProjection_surjective C.datum
local notation "L" => borelUnipotentSplitting hc hk (NeZero.pos n) hs
local notation "U" => B.unipotentSubgroup (Adeles K)

/-- Restriction of the adelic Borel splitting to the block radical. -/
def adelicRadicalLift : U →* G := (L).val.comp (Subgroup.inclusion (radical_le_upper B))

theorem adelicRadicalLift_projects (u : U) : q (C.adelicRadicalLift B u) = u.val :=
  (L).property (Subgroup.inclusion (radical_le_upper B) u)

theorem continuous_adelicRadicalLift : Continuous (C.adelicRadicalLift B) :=
  (continuous_borelUnipotentSplitting (NeZero.pos n) hc hk hs (cov).isLocalHomeomorph).comp
    (continuous_subtype_val.subtype_mk _)

/-- The closed semidirect product in the adelic cover, with full preimage
of the block Levi and the canonically split radical. -/
def adelicTriple : Triple G :=
  (linearTriple (R := Adeles K) B).centralLift q (C.adelicRadicalLift B)
    (C.adelicRadicalLift_projects B) n (radical_pow_surjective B n (by
      have hp : IsUnit (n : K) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne n))
      simpa only [map_natCast] using hp.map (algebraMap K (Adeles K)))) hc hk
    (cov).isLocalHomeomorph.continuous (C.continuous_adelicRadicalLift B)

/-- The covered Levi projection with the kernel given by the radical lift. -/
def adelicParabolicLeviProjection : C.adelicParabolic B →* coveredLevi q B :=
  (C.adelicTriple B).projection

theorem adelicParabolicLeviProjection_eq_one_iff (p : C.adelicParabolic B) :
    C.adelicParabolicLeviProjection B p = 1 ↔ p.val ∈ (C.adelicRadicalLift B).range :=
  (C.adelicTriple B).projection_eq_one_iff p

end Langlands.KazhdanPatterson.KPTraceCoverData
