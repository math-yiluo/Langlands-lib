import Langlands.Covering.KazhdanPatterson.KPTraceHaarImages
import Langlands.Covering.KazhdanPatterson.KPTraceCutoffImages
import Langlands.Covering.KazhdanPatterson.KPTraceQuotientCentre
import Langlands.Covering.KazhdanPatterson.KPTraceIdeleKernel
import Langlands.Covering.KazhdanPatterson.KPTraceTensorCutoffs

/-! # Matched masses of the two rational central cutoffs -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory MeasureTheory.Measure Global TraceFormula NumberField
open GeneralLinear (scalar)
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction

section Rational
variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "H" => AdelicGL.determinantNormOne K r
local notation "X" => Subgroup.center H
local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "Λ" => Subgroup.subgroupOf Δ X
local notation "ι" => kpTraceNormOneEmbedding K r

private theorem rational_power (hr : 0 < r) (q : ℕ) [NeZero q]
    (hζ : (primitiveRoots q K).Nonempty) (f : X →* X) (hf : ∀ x, f x = x ^ q) :
    (Λ).map f = Λ ⊓ f.range ∧ Nat.card (f.comp (Λ).subtype).ker = q := by
  let j := ((ι).comp (scalar (n := r) (R := K))).codRestrict X kpTraceNormOneEmbedding_center
  have hj (a : Kˣ) : j a ∈ Λ := ⟨scalar a,rfl⟩
  have hi : Function.Injective j := fun _ _ h => (GeneralLinear.scalarEmbedding hr).injective
    (kpTraceNormOneEmbedding_injective (congrArg Subtype.val h))
  have hs (x : X) (hx : x ∈ Λ) : ∃ a : Kˣ, j a = x := by
    let e := kpTraceRationalScalarEquiv Δ ι ⊤ hr kpTraceNormOneEmbedding_injective
      kpTraceNormOneEmbedding_range (fun a => iff_of_true (Subgroup.mem_top _) (kpTraceNormOneEmbedding_center a))
    obtain ⟨a,ha⟩ := e.surjective ⟨x,hx⟩
    exact ⟨a.val,congrArg Subtype.val ha⟩
  constructor
  · apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨by rw [hf]; exact (Λ).pow_mem hx _,⟨x,rfl⟩⟩
    · rintro z ⟨hz,x,hx⟩
      obtain ⟨a,rfl⟩ := hs z hz
      obtain ⟨u,_,hu⟩ := kpTrace_normOne_center_scalar hr.ne' x.val x.property
      have hpow : u ^ q = diagonalUnits K a := by
        apply (GeneralLinear.scalarEmbedding hr).injective
        change AdelicGL.scalar K r (u ^ q) = AdelicGL.scalar K r (diagonalUnits K a)
        rw [map_pow,hu,← kpTraceNormOneEmbedding_scalar]
        rw [hf] at hx
        exact congrArg (fun t : X => t.val.val) hx
      obtain ⟨b,hb⟩ := exists_pow_eq_of_idele_pow_eq_principal hζ hpow
      exact ⟨j b,hj _,by rw [hf,← map_pow,hb]⟩
  · let T := (f.comp (Λ).subtype).ker
    have hm (a : rootsOfUnity q K) : (⟨j a.val,hj _⟩ : Λ) ∈ T := by
      change f (j a.val) = 1
      rw [hf,← map_pow,(mem_rootsOfUnity q a.val).mp a.property,map_one]
    let t : rootsOfUnity q K → T := fun a => ⟨_,hm a⟩
    have ht : Function.Bijective t := by
      constructor
      · intro a b h
        exact Subtype.ext (hi (congrArg (fun z : T => z.val.val) h))
      · intro z
        obtain ⟨a,ha⟩ := hs _ z.val.property
        have hk : f z.val.val = 1 := z.property
        have he : a ^ q = 1 := by
          apply hi
          rw [map_pow,ha,map_one,← hf,hk]
        exact ⟨⟨a,(mem_rootsOfUnity q a).mpr he⟩,Subtype.ext (Subtype.ext ha)⟩
    exact (Nat.card_congr (Equiv.ofBijective t ht).symm).trans
      ((mem_primitiveRoots (NeZero.pos q)).mp hζ.choose_spec).card_rootsOfUnity
end Rational

private theorem rational_projection {M H : Type} [Group M] [Group H]
    (Γ : Subgroup M) (Δ : Subgroup H) (P : M →* H) (hk : P.ker ≤ Subgroup.center M)
    (hr : Γ.map P = Δ) (hi : Set.InjOn P Γ)
    (g : Subgroup.center M →* Subgroup.center H) (hg : ∀ z, (g z).val = P z.val) :
    (Γ.subgroupOf (Subgroup.center M)).map g = Δ.subgroupOf (Subgroup.center H) ⊓ g.range ∧
    Nat.card (g.comp (Γ.subgroupOf (Subgroup.center M)).subtype).ker = 1 := by
  constructor
  · apply le_antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨show (g z).val ∈ Δ by rw [hg,← hr]; exact ⟨_,hz,rfl⟩,⟨z,rfl⟩⟩
    · rintro x ⟨hx,z,rfl⟩
      have hm : P z.val ∈ Γ.map P := by rw [hr,← hg]; exact hx
      obtain ⟨y,hy,he⟩ := hm
      have hc : y * z.val⁻¹ ∈ Subgroup.center M := hk (by
        rw [MonoidHom.mem_ker,map_mul,he,map_inv,mul_inv_cancel])
      have hcy : y ∈ Subgroup.center M := by
        simpa using (Subgroup.center M).mul_mem hc z.property
      exact ⟨⟨y,hcy⟩,hy,Subtype.ext ((hg _).trans (he.trans (hg z).symm))⟩
  · refine (congrArg (fun S : Subgroup (Γ.subgroupOf (Subgroup.center M)) => Nat.card S)
      (MonoidHom.ker_eq_bot _ ?_)).trans Subgroup.card_bot
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact hi a.property b.property ((hg a.val).symm.trans ((congrArg Subtype.val h).trans (hg b.val)))

private theorem split_kernel {E G M H U : Type} [Group E] [Group G] [Group M] [Group H]
    [Group U] [TopologicalSpace E] [TopologicalSpace G] [TopologicalSpace M]
    [TopologicalSpace H] [TopologicalSpace U] (d : E ≃ₜ* U × M) (e : G ≃ₜ* U × H)
    (π : E →* G) (P : M →* H) (hk : π.ker ≤ Subgroup.center E)
    (hd : ∀ y, e (π y) = ((d y).1,P (d y).2)) : P.ker ≤ Subgroup.center M := by
  intro y hy
  let t := d.symm (1,y)
  have ht : d t = (1,y) := d.apply_symm_apply _
  have h : t ∈ π.ker := by
    apply MonoidHom.mem_ker.mpr
    apply e.injective
    rw [hd,ht,map_one]
    exact Prod.ext rfl (MonoidHom.mem_ker.mp hy)
  have hc : (1,y) ∈ Subgroup.center (U × M) := Subgroup.map_center_le_center d.surjective ⟨_,hk h,ht⟩
  rw [Subgroup.center_prod] at hc
  exact hc.2

open private rational_image from Langlands.Covering.KazhdanPatterson.KPSplitCentreRationalGeometry
namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "D" => C.datum
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "d" => kpTraceCoverSplit D C.levels C.proj (Nat.succ_ne_zero r)
  (fun a => Subtype.ext a.property)
local notation "e" => ContinuousMulEquiv.symm (kpTraceNormSplit (K := K) (Nat.succ_ne_zero r))
local notation "q₀" => n / kpCenterDegree (r+1) n c
local notation "π₀" => kpNumberFieldAdelicProjection D
local notation "P" => kpSplitCentreQuotientProjection D (Nat.succ_ne_zero r)
local notation "X" => Subgroup.center H
local notation "Y" => Subgroup.center M
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "Γ" => kpSplitCentreRationalSubgroup D C.rationalLift
local notation "Λ" => (Δ).subgroupOf X
local notation "Ξ" => (Γ).subgroupOf Y
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor

/-- The quotient centre normalization makes the rational cutoff integrals equal. -/
def CutoffMassStatement [IsTotallyComplex K] : Prop :=
  ∀ [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X]
    (ν : Measure X) [ν.IsHaarMeasure] (ρ : Measure Y),
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    ∀ [BorelSpace Y] [ρ.IsHaarMeasure], C.ProjectedQuotientCentres ν ρ →
    ∀ {w : X → ℂ} {v : Y → ℂ}, C.Cutoffs w v → (∫ x, w x ∂ν) = ∫ y, v y ∂ρ

theorem cutoffMass [IsTotallyComplex K] : C.CutoffMassStatement := by
  intro _ _ _ ν _ ρ
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  intro _ _ h w v hw
  obtain ⟨_,_,_,_,_,_,hg,hg',hg'',hh,_,_,_,ht,ht',ht''⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  have : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : T2Space H := Topology.IsEmbedding.subtypeVal.t2Space
  have : SecondCountableTopology X := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : LocallyCompactSpace X := (show IsClosed ((X) : Set H) by
    rw [Subgroup.coe_center,← Set.centralizer_univ]
    exact Set.isClosed_centralizer _).locallyCompactSpace
  let := kpTraceNormOneRational_discrete K (r+1)
  let := kpSplitCentreRational_discreteTopology D C.rationalLift hσ C.levels C.proj (Nat.succ_ne_zero r)
  let := discreteTopology_subgroupOf Δ X
  let := discreteTopology_subgroupOf Γ Y
  let : CommGroup X :=
    { (inferInstance : Group X) with
      mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.property a.val) }
  let q := q₀
  have hn : n = kpCenterDegree (r+1) n c * q := (Nat.mul_div_cancel' (kpCenterDegree_dvd (r+1) n c)).symm
  have hj : 0 < q := Nat.pos_of_dvd_of_pos ⟨_,hn.trans (mul_comm _ _)⟩ (NeZero.pos n)
  have : NeZero q := ⟨hj.ne'⟩
  have hζq : (primitiveRoots q K).Nonempty := ⟨_,(mem_primitiveRoots hj).mpr
    (IsPrimitiveRoot.pow (NeZero.pos n) ((mem_primitiveRoots (NeZero.pos n)).mp hζ.choose_spec) hn)⟩
  let f : X →* X := powMonoidHom q
  have hf : IsProperMap f := proper_normOneCentre_pow (K := K) r _ hj
  have hg := C.proper_quotientCentreProjection
  have hmap : ((q : ℝ≥0)⁻¹ • ν).map f = ρ.map C.quotientCentreProjection := by
    rw [Measure.map_smul _ hf.continuous.measurable.aemeasurable]
    exact Eq.symm h
  have : ((q : ℝ≥0)⁻¹ • ν).IsHaarMeasure :=
    IsHaarMeasure.nnreal_smul _ (inv_ne_zero (Nat.cast_ne_zero.mpr hj.ne'))
  have he := kpTrace_range_of_map hf hg hmap
  have he' : f.range = C.quotientCentreProjection.range := SetLike.coe_injective he
  obtain ⟨hl,hk⟩ := rational_power (Nat.succ_pos r) q hζq f (fun _ => rfl)
  have hker := split_kernel d e (π₀) (P) (kpNumberFieldAdelicProjection_ker_le_center D)
    C.split_projection_apply
  obtain ⟨hr,hi⟩ := rational_projection Γ Δ (P) hker
    (rational_image D C.rationalLift hσ (Nat.succ_ne_zero r))
    (kpTraceProjection_injOn D C.rationalLift hσ (Nat.succ_ne_zero r))
    C.quotientCentreProjection (fun _ => rfl)
  have : DiscreteTopology ((Λ).map f) := by
    have hd : IsDiscrete ((Λ) : Set X) := SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance
    exact SetLike.isDiscrete_iff_discreteTopology.mp (hd.mono (show (Λ).map f ≤ Λ by rw [hl]; exact inf_le_left))
  exact kpTraceCutoffImages Λ Ξ f C.quotientCentreProjection hf hg he
    (by rw [hl,hr,he']) q hj hk hi ν ρ h hw.1 hw.2

end KPTraceCoverData
end Langlands.KazhdanPatterson
