import Langlands.Covering.KazhdanPatterson.KPLeviAdelicRadical
import Langlands.Covering.KazhdanPatterson.CoverBorelGeometry

/-! # Continuity and one-place restriction of the covered Levi projection -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 480000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson.KPTraceCoverData
open GeneralLinear ClosedSemidirect
open NumberField IsDedekindDomain KTheory Global Covering.GenuineAutomorphic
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
local notation "P" => C.adelicParabolic B

theorem continuous_adelicParabolicLeviProjection : Continuous (C.adelicParabolicLeviProjection B) := by
  let p₀ (p : P) : B.parabolic (Adeles K) := ⟨q p.val,p.property⟩
  have hp₀ : Continuous p₀ :=
    ((cov).isLocalHomeomorph.continuous.comp continuous_subtype_val).subtype_mk _
  let m₀ (p : P) := B.leviInParabolic (Adeles K) (B.leviProjection (Adeles K) (p₀ p))
  have hm₀ : Continuous m₀ := (B.leviInParabolicContinuous _).continuous.comp
    ((B.leviProjectionContinuous _).continuous.comp hp₀)
  let u₀ (p : P) : B.unipotentSubgroup (Adeles K) :=
    ⟨(p₀ p * (m₀ p)⁻¹).val, ⟨p₀ p * (m₀ p)⁻¹, by
      change B.leviProjection (Adeles K) (p₀ p * (m₀ p)⁻¹) = 1
      simp [m₀], rfl⟩⟩
  have hu₀ : Continuous u₀ := (continuous_subtype_val.comp (hp₀.mul hm₀.inv)).subtype_mk _
  let u (p : P) : (C.adelicTriple B).U := ⟨C.adelicRadicalLift B (u₀ p),u₀ p,rfl⟩
  have hu : Continuous u := ((C.continuous_adelicRadicalLift B).comp hu₀).subtype_mk _
  refine (C.adelicTriple B).continuous_projection_of hu ?_
  intro p
  change q ((C.adelicRadicalLift B (u₀ p))⁻¹ * p.val) ∈ B.leviSubgroup (Adeles K)
  rw [map_mul, map_inv, adelicRadicalLift_projects]
  change (q p.val * (m₀ p).val⁻¹)⁻¹ * q p.val ∈ _
  rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  exact ⟨B.leviProjection (Adeles K) (p₀ p), rfl⟩

/-- The covered parabolic projection as a continuous homomorphism. -/
def continuousAdelicParabolicLeviProjection : ContinuousMonoidHom P (coveredLevi q B) where
  toMonoidHom := C.adelicParabolicLeviProjection B
  continuous_toFun := C.continuous_adelicParabolicLeviProjection B

variable (v : Global.FinitePlace K)
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "hn" => kpFinitePlace_natCast_ne_zero (n := n) v
local notation "s" => kpRadicalSection σ hn B

private theorem twisted_radical_projects (x : B.unipotentSubgroup Fv) :
    q (C.twistedEmbedding v (s x)) ∈ B.unipotentSubgroup (Adeles K) := by
  have hx (w : KTheory.NumberFieldPlace K) :
      (C.twistedEmbedding v (s x)).right w ∈ B.unipotentSubgroup _ := by
    by_cases hw : w = Sum.inl v
    · subst w
      rw [twistedEmbedding_right_self]
      change NormalizedTwoCocycle.Extension.projection σ (s x) ∈ _
      rw [projection_kpRadicalSection]
      exact x.property
    · rw [twistedEmbedding_right_of_ne _ v _ hw]
      exact one_mem _
  apply (B.mem_unipotentSubgroup_iff _ _).mpr
  constructor
  · apply (B.mem_parabolic_iff _ _).mpr
    intro i j a b hij
    apply kpAdele_ext
    intro w
    rw [← kpAdelicGLEval_apply_val, kpAdelicGLEval_kpNumberFieldAdelicProjection, map_zero]
    exact (B.mem_parabolic_iff _ _).mp ((B.mem_unipotentSubgroup_iff _ _).mp (hx w)).1 i j a b hij
  · intro i a b
    apply kpAdele_ext
    intro w
    rw [← kpAdelicGLEval_apply_val, kpAdelicGLEval_kpNumberFieldAdelicProjection]
    have hh := ((B.mem_unipotentSubgroup_iff _ _).mp (hx w)).2 i a b
    by_cases hab : a = b
    · rw [ite_eq_left hab, map_one]; rwa [ite_eq_left hab] at hh
    · rw [ite_eq_right hab, map_zero]; rwa [ite_eq_right hab] at hh

theorem twistedEmbedding_radical (x : B.unipotentSubgroup Fv) :
    C.twistedEmbedding v (s x) ∈ (C.adelicRadicalLift B).range := by
  obtain ⟨y,hy⟩ := (B.unipotentSubgroupPowerEquiv n hn).surjective x
  change y ^ n = x at hy
  rw [← hy, map_pow, map_pow]
  let z : B.unipotentSubgroup (Adeles K) := ⟨_,C.twisted_radical_projects B v y⟩
  refine ⟨z ^ n, ?_⟩
  rw [map_pow]
  exact pow_eq_of_map_eq_of_central_kernel n q hc hk (C.adelicRadicalLift_projects B z)

theorem adelicParabolicLeviProjection_twistedParabolicEmbedding
    (D : LocalSplitData (NormalizedTwoCocycle.Extension.projection (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ))) :
    letI := D.topology
    let T := kpParabolicTriple σ D hn B
    ∀ p : T.P, C.adelicParabolicLeviProjection B (C.twistedParabolicEmbedding B v p) =
      C.twistedLeviEmbedding v B (T.projection p) := by
  let := D.topology
  intro T p
  obtain ⟨⟨u,m⟩,rfl⟩ := T.combine_bijective.surjective p
  have hu : C.twistedEmbedding v u.val ∈ (C.adelicTriple B).U := by
    obtain ⟨x,hx⟩ : u.val ∈ (s).range := u.property
    rw [← hx]
    exact C.twistedEmbedding_radical B v x
  let u' : (C.adelicTriple B).U := ⟨_,hu⟩
  have he : C.twistedParabolicEmbedding B v (T.combine u m) =
      (C.adelicTriple B).combine u' (C.twistedLeviEmbedding v B m) :=
    Subtype.ext (map_mul (C.twistedEmbedding v) u.val m.val)
  rw [he, T.projection_combine]
  exact (C.adelicTriple B).projection_combine _ _

end Langlands.KazhdanPatterson.KPTraceCoverData
