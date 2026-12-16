import Langlands.Covering.KazhdanPatterson.KPAffineTamePower
import Langlands.Covering.KazhdanPatterson.CoverIwahoriTransport
import Langlands.Covering.KazhdanPatterson.MetaplecticStarMap
import Langlands.Covering.KazhdanPatterson.LocalSplitCompactness
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-! # Splitting a tame cover over the Iwahori radical -/

noncomputable section
namespace Langlands.KazhdanPatterson
open AffineGeneric ValuativeRel CharZeroLocalField Filter
open scoped _root_.Topology
open NormalizedTwoCocycle.Extension (projection projection_surjective)
attribute [local instance] trivialCoefficientAction

private theorem compact_complement {E G : Type*} [Group E] [Group G]
    [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [TopologicalSpace G]
    (f : E →* G) (hf : IsOpenMap f) (U : OpenSubgroup E) (hi : Set.InjOn f U)
    {p n : ℕ} (hp : p.Prime) (hn : p.Coprime n) (he : ∀ x ∈ f.ker, x ^ n = 1)
    (ht : ∀ x : E, Tendsto (fun j : ℕ => f x ^ (p ^ j)) atTop (𝓝 1)) :
    ∃ S : Subgroup E, IsOpen (S : Set E) ∧ S.map f = f.range ∧ Set.InjOn f S := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨N, hN⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    (show IsClopen (U : Set E) from ⟨U.isClosed, U.isOpen⟩) U.one_mem
  let q := QuotientGroup.mk' N.toSubgroup
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  let A := f.ker.map q
  have : A.Normal := Subgroup.Normal.map inferInstance q hq
  have : Finite (E ⧸ N.toSubgroup) := inferInstance
  have ha : p.Coprime (Nat.card A) := by
    refine hp.coprime_iff_not_dvd.mpr fun hd => ?_
    obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := A) p hd
    apply hp.coprime_iff_not_dvd.mp hn
    rw [← hx]
    apply orderOf_dvd_of_pow_eq_one
    apply Subtype.ext
    change (x.val : E ⧸ N.toSubgroup) ^ n = 1
    obtain ⟨y,hy,hy'⟩ := x.property
    rw [← hy', ← map_pow, he _ hy, map_one]
  have hb : IsPGroup p ((E ⧸ N.toSubgroup) ⧸ A) := by
    intro x
    obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective A x
    obtain ⟨y,rfl⟩ := hq z
    have hopen : IsOpen (f '' (N : Set E)) := hf _ N.toOpenSubgroup.isOpen
    have hmem : (1 : G) ∈ f '' (N : Set E) := ⟨1,N.toSubgroup.one_mem,map_one f⟩
    obtain ⟨j,u,hu,heq⟩ := ((ht y).eventually (hopen.mem_nhds hmem)).exists
    refine ⟨j, ?_⟩
    rw [← map_pow, ← map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    refine ⟨y ^ (p ^ j) * u⁻¹, ?_, ?_⟩
    · apply MonoidHom.mem_ker.mpr
      rw [map_mul, map_inv, map_pow, heq, mul_inv_cancel]
    · have hu' : q u = 1 := (QuotientGroup.eq_one_iff _).mpr hu
      rw [map_mul, map_inv, hu', inv_one, mul_one]
  obtain ⟨k,hk⟩ := hb.exists_card_eq
  have hcop : (Nat.card A).Coprime A.index := by
    rw [Subgroup.index_eq_card, hk]
    exact ha.symm.pow_right k
  obtain ⟨B,hB⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  refine ⟨B.comap q, ?_, ?_, ?_⟩
  · apply Subgroup.isOpen_mono (H₁ := N.toSubgroup) ?_ N.toOpenSubgroup.isOpen
    intro u hu
    have hu' : q u = 1 := (QuotientGroup.eq_one_iff _).mpr hu
    change q u ∈ B
    rw [hu']
    exact B.one_mem
  · apply le_antisymm (Subgroup.map_le_range _ _)
    rintro _ ⟨x,rfl⟩
    obtain ⟨⟨a,b⟩,hab⟩ := hB.2 (q x)
    change a.val * b.val = q x at hab
    obtain ⟨y,hy,hy'⟩ := a.property
    refine ⟨y⁻¹ * x, ?_, ?_⟩
    · change q (y⁻¹ * x) ∈ B
      rw [map_mul, map_inv, hy', ← hab, inv_mul_cancel_left]
      exact b.property
    · rw [map_mul, map_inv, MonoidHom.mem_ker.mp hy, inv_one, one_mul]
  · intro x hx y hy hxy
    have h : x * y⁻¹ ∈ f.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, mul_inv_cancel]
    have hq' : q (x * y⁻¹) = 1 := (Subgroup.disjoint_def.mp hB.disjoint)
      (Subgroup.mem_map_of_mem q h) ((B.comap q).mul_mem hx ((B.comap q).inv_mem hy))
    exact mul_inv_eq_one.mp (hi (hN ((QuotientGroup.eq_one_iff _).mp hq')) U.one_mem
      ((MonoidHom.mem_ker.mp h).trans (map_one _).symm))

open private coprime_of_residue from Langlands.Covering.KazhdanPatterson.KPAffineTamePower

/-- For a tame central cover split on some open subgroup, the Iwahori radical
has a compact open lift projecting bijectively onto it. The lift consists of
all the `n`-th powers of elements lying above the radical. -/
def KPAffineSplittingStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {m n : ℕ} {A : Type*} [CommGroup A] [Finite A]
    (σ : CentralTwoCocycle (GeneralLinear (m+1) F) A) (D : LocalSplitData (projection σ)),
    (∀ a : A, a ^ n = 1) → (n : Residue F) ≠ 0 →
    letI := D.topology
    ∃ S : Subgroup σ.Extension, IsOpen (S : Set σ.Extension) ∧ IsCompact (S : Set σ.Extension) ∧
      S.map (projection σ) = iwahoriRadical m ∧ Set.InjOn (projection σ) S ∧
      ∀ y, y ∈ S ↔ ∃ x : σ.Extension, projection σ x ∈ iwahoriRadical m ∧ x ^ n = y

theorem kpAffineSplitting : KPAffineSplittingStatement := by
  intro F _ _ _ _ m n A _ _ σ D hA hn
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (m+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (m+1)
  let I := iwahoriRadical (F := F) m
  let H := I.comap (projection σ)
  have hH : IsOpen (H : Set σ.Extension) := isOpen_iwahoriRadical.preimage D.continuous_projection
  have hfin : ((projection σ).ker : Set σ.Extension).Finite := by
    have : Finite (projection σ).ker := Finite.of_injective σ.kernelCoefficient fun a b h => by
      apply Subtype.ext
      rw [← σ.inl_kernelCoefficient a, ← σ.inl_kernelCoefficient b, h]
    exact Set.toFinite _
  have hcomp : IsCompact (H : Set σ.Extension) := D.isCompact_preimage
    (projection_surjective σ) hfin isCompact_iwahoriRadical
  have : CompactSpace H := isCompact_iff_compactSpace.mp hcomp
  let f := (projection σ).comp H.subtype
  have hf : IsOpenMap f := D.isOpenMap_projection.comp hH.isOpenMap_subtype_val
  let U := (D.liftOpenSubgroup ⊤).comap H.subtype continuous_subtype_val
  have hi : Set.InjOn f U := fun _ hx _ hy h =>
    Subtype.ext (D.injOn_projection_liftSubgroup ⊤ hx hy h)
  have he (x : H) (hx : x ∈ f.ker) : x ^ n = 1 := by
    have hx' : projection σ x.val = 1 := hx
    apply Subtype.ext
    change x.val ^ n = (1 : σ.Extension)
    rw [pow_eq_kpNthPowerLift σ hA, hx', ← map_one (projection σ),
      ← pow_eq_kpNthPowerLift σ hA, one_pow]
  obtain ⟨B,ho,hB,hinj⟩ := compact_complement f hf U hi (residueChar_prime F)
    (coprime_of_residue hn) he (fun x => kpAffine_tendsto x.property)
  let S := B.map H.subtype
  have hs : S.map (projection σ) = I := by
    rw [show S = B.map H.subtype from rfl, Subgroup.map_map, hB]
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact x.property
    · intro x hx
      obtain ⟨y,rfl⟩ := projection_surjective σ x
      exact ⟨⟨y,hx⟩,rfl⟩
  have hsi : Set.InjOn (projection σ) S := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
    exact congrArg H.subtype (hinj hx hy hxy)
  refine ⟨S, hH.isOpenMap_subtype_val _ ho, ?_, hs, hsi, ?_⟩
  · exact (B.isClosed_of_isOpen ho).isCompact.image continuous_subtype_val
  have hp (x : σ.Extension) (hx : projection σ x ∈ I) : x ^ n ∈ S := by
    rw [← hs] at hx
    obtain ⟨z,hz,hzx⟩ := hx
    rw [pow_eq_kpNthPowerLift σ hA, ← hzx, ← pow_eq_kpNthPowerLift σ hA]
    exact S.pow_mem hz n
  intro y
  constructor
  · intro hy
    have hy' : projection σ y ∈ I := hs ▸ Subgroup.mem_map_of_mem _ hy
    obtain ⟨g,hg,hgy⟩ := (kpAffineTamePower hn m).surjOn hy'
    obtain ⟨x,rfl⟩ := projection_surjective σ g
    exact ⟨x,hg,hsi (hp x hg) hy ((map_pow _ _ _).trans hgy)⟩
  · rintro ⟨x,hx,rfl⟩
    exact hp x hx

end Langlands.KazhdanPatterson
