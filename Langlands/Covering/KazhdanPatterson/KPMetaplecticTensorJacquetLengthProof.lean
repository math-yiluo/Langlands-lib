import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorJacquetLengthStatement
import Langlands.Covering.KazhdanPatterson.KPJacquetPowerComparison
import Langlands.Covering.KazhdanPatterson.KPFiniteBlockComparisons
import Langlands.Covering.KazhdanPatterson.KPJacquetFiniteLength
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductComparison
import Langlands.Covering.KazhdanPatterson.LocalSplitSigmaCompact

/-! # Length of the Jacquet module of a metaplectic tensor product -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Representation Clifford
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (inl projection)
open scoped commutatorElement

universe u

attribute [local instance] trivialCoefficientAction

section CentralCoinduction

variable {L Q : Type*} [Group L] [Group Q] {Z : Subgroup L} {φ : Q →* L}
  {ω : Z →* ℂˣ} (hZ : Z ≤ Subgroup.center L)
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ Q V} {σ : Representation ℂ Q W}

private theorem compatible_of_scalars
    (h : ∀ (q : Q) (hq : φ q ∈ Z) (v : V), ρ q v = (ω ⟨φ q, hq⟩ : ℂ) • v) :
    CentralDescentCompatible Z φ ω ρ where
  compat := h
  ker_le q hq := by
    rw [MonoidHom.mem_ker] at hq ⊢
    apply Units.ext
    rw [Representation.asGroupHom_apply, Units.val_one]
    apply LinearMap.ext
    intro v
    have hqZ : φ q ∈ Z := hq ▸ Z.one_mem
    have hz : (⟨φ q, hqZ⟩ : Z) = 1 := Subtype.ext hq
    simpa only [hz, map_one, Units.val_one, one_smul, Module.End.one_apply] using h q hqZ v

private theorem compatible_of_injective (f : ρ.IntertwiningMap σ) (hf : Function.Injective f)
    (hσ : CentralDescentCompatible Z φ ω σ) : CentralDescentCompatible Z φ ω ρ := by
  apply compatible_of_scalars
  intro q hq v
  exact hf ((IntertwiningMap.isIntertwining _ _ f q v).trans
    ((hσ.compat q hq (f v)).trans (map_smul f (ω ⟨φ q, hq⟩ : ℂ) v).symm))

private theorem compatible_of_surjective (f : ρ.IntertwiningMap σ) (hf : Function.Surjective f)
    (hρ : CentralDescentCompatible Z φ ω ρ) : CentralDescentCompatible Z φ ω σ := by
  apply compatible_of_scalars
  intro q hq w
  obtain ⟨v, rfl⟩ := hf w
  exact (IntertwiningMap.isIntertwining _ _ f q v).symm.trans
    ((congrArg f (hρ.compat q hq v)).trans (map_smul f (ω ⟨φ q, hq⟩ : ℂ) v))

private theorem repLength_centralCoind_powers (k l : ℕ)
    (hρ : CentralDescentCompatible Z φ ω ρ) (hσ : CentralDescentCompatible Z φ ω σ)
    (e : (piRepresentation fun _ : Fin k => ρ).Equiv (piRepresentation fun _ : Fin l => σ)) :
    k * repLength (centralCoind Z φ hZ ω ρ hρ) = l * repLength (centralCoind Z φ hZ ω σ hσ) := by
  let eρ := centralCoindPiEquiv Z φ hZ ω (fun _ : Fin k => ρ) (fun _ => hρ)
  let eσ := centralCoindPiEquiv Z φ hZ ω (fun _ : Fin l => σ) (fun _ => hσ)
  let ep := centralCoindEquiv Z φ hZ ω
    (CentralDescentCompatible.pi (fun _ : Fin k => ρ) (fun _ => hρ))
    (CentralDescentCompatible.pi (fun _ : Fin l => σ) (fun _ => hσ)) e
  have h := repLength_congr (eρ.symm.trans (ep.trans eσ))
  rw [repLength_piRepresentation_const, repLength_piRepresentation_const] at h
  exact h

private theorem eq_of_scaled_lengths (k d : ℕ) (hk : k ≠ 0) (hd : d ≠ 0)
    {a b x y : ℕ∞} (hx : a = d * x) (hy : b = k * y) (h : k * a = d * b) : x = y := by
  rw [hx, hy, mul_left_comm (↑d : ℕ∞) (↑k : ℕ∞)] at h
  have inj (n : ℕ) (hn : n ≠ 0) : Function.Injective ((n : ℕ∞) * ·) :=
    (ENat.mul_right_strictMono (by exact_mod_cast hn) (ENat.natCast_ne_top n)).injective
  exact inj d hd (inj k hk h)

private theorem exists_repLength_centralCoind_eq_sum_of_filtration [(Z ⊔ φ.range).Normal]
    {N : ℕ} (s : ObjectRepFiltration (Rep.of ρ) N) (hρ : CentralDescentCompatible Z φ ω ρ) :
    ∃ hgr : ∀ i, CentralDescentCompatible Z φ ω (s.gradedRepresentation i).ρ,
      repLength (centralCoind Z φ hZ ω ρ hρ) =
        ∑ i, repLength (centralCoind Z φ hZ ω (s.gradedRepresentation i).ρ (hgr i)) := by
  let incl (j : Fin (N + 1)) : (s.subrepresentation j).toRepresentation.IntertwiningMap ρ :=
    ⟨(s.subrepresentation j).toSubmodule.subtype, fun _ => rfl⟩
  have hstep (j : Fin (N + 1)) : CentralDescentCompatible Z φ ω (s.subrepresentation j).toRepresentation :=
    compatible_of_injective (incl j) Subtype.val_injective hρ
  have hgr (i : Fin N) : CentralDescentCompatible Z φ ω (s.gradedRepresentation i).ρ :=
    compatible_of_surjective (s.gradedProjection i).hom (s.gradedProjection_surjective i) (hstep i.succ)
  refine ⟨hgr, ?_⟩
  let step (j : Fin (N + 1)) :=
    repLength (centralCoind Z φ hZ ω (s.subrepresentation j).toRepresentation (hstep j))
  let grade (i : Fin N) :=
    repLength (centralCoind Z φ hZ ω (s.gradedRepresentation i).ρ (hgr i))
  have hzero : step 0 = 0 := by
    have hsub : Subsingleton (s.subrepresentation 0).toSubmodule := by
      rw [s.subrepresentation_zero]
      constructor
      intro a b
      apply Subtype.ext
      have ha : a.val = 0 := a.property
      have hb : b.val = 0 := b.property
      exact ha.trans hb.symm
    exact repLength_eq_zero_iff.mpr ⟨fun f g =>
      Subtype.ext (funext fun x => hsub.elim (f.val x) (g.val x))⟩
  have hlast : step (Fin.last N) = repLength (centralCoind Z φ hZ ω ρ hρ) := by
    let f := incl (Fin.last N)
    have hf : Function.Surjective f := by
      intro v
      have hv : v ∈ s.subrepresentation (Fin.last N) := s.subrepresentation_last.symm ▸ trivial
      exact ⟨⟨v, hv⟩, rfl⟩
    let e := Representation.Equiv.mk
      (LinearEquiv.ofBijective f.toLinearMap ⟨Subtype.val_injective, hf⟩) f.isIntertwining'
    exact repLength_congr (centralCoindEquiv Z φ hZ ω (hstep (Fin.last N)) hρ e)
  have hadd (i : Fin N) : step i.succ = step i.castSucc + grade i := by
    have hle := s.monotone_subrepresentation (Fin.castSucc_le_succ i)
    let f : (s.subrepresentation i.castSucc).toRepresentation.IntertwiningMap
        (s.subrepresentation i.succ).toRepresentation :=
      ⟨Submodule.inclusion hle, fun _ => rfl⟩
    let g := (s.gradedProjection i).hom
    have hexact : LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap := by
      ext v
      constructor
      · rintro ⟨w, rfl⟩
        exact (s.gradedProjection_eq_zero_iff i _).mpr w.property
      · intro hv
        exact ⟨⟨v.val, (s.gradedProjection_eq_zero_iff i v).mp hv⟩, Subtype.ext rfl⟩
    exact repLength_centralCoind_eq_add Z φ hZ ω (hstep i.castSucc) (hstep i.succ) (hgr i) f g
      (Submodule.inclusion_injective hle) (s.gradedProjection_surjective i) hexact
  have hsum : ∀ j : ℕ, (hj : j ≤ N) →
      step ⟨j, Nat.lt_succ_of_le hj⟩ = ∑ i : Fin j, grade ⟨i, i.isLt.trans_le hj⟩ := by
    intro j
    induction j with
    | zero =>
      intro hj
      rw [show (⟨0, Nat.lt_succ_of_le hj⟩ : Fin (N + 1)) = 0 from Fin.ext (by simp)]
      simpa only [Finset.univ_eq_empty, Finset.sum_empty] using hzero
    | succ j ih =>
      intro hj
      have hj' : j < N := hj
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih hj'.le]
      exact hadd ⟨j, hj'⟩
  exact hlast.symm.trans (hsum N le_rfl)

private theorem repLength_centralCoind_external_eq [(Z ⊔ φ.range).Normal]
    {N : ℕ} {Γ : Fin N → Type*} [∀ i, Group (Γ i)]
    (A : ∀ i, Rep ℂ (Γ i)) (r : Fin N → ℕ)
    (s : ∀ i, ObjectRepFiltration (A i) (r i)) (hs : ∀ i, (s i).HasSimpleFactors)
    (p : Q →* ∀ i, Γ i) (k : ℕ)
    (hY : CentralDescentCompatible Z φ ω ((FiniteTensor.external fun i => (A i).ρ).comp p))
    (hcount : ∀ (j : ∀ i, Fin (r i))
      (hj : CentralDescentCompatible Z φ ω
        ((FiniteTensor.external fun i => ((s i).gradedRepresentation (j i)).ρ).comp p)),
      repLength (centralCoind Z φ hZ ω _ hj) = k) :
    repLength (centralCoind Z φ hZ ω _ hY) = k * ∏ i, repLength (A i).ρ := by
  obtain ⟨m, fl, E, hgraded⟩ := FiniteTensorFiltration.exists_external N A r s
  obtain ⟨hc, hlen⟩ := exists_repLength_centralCoind_eq_sum_of_filtration hZ (fl.comp p) hY
  have hgrade (j : Fin m) :
      repLength (centralCoind Z φ hZ ω ((fl.comp p).gradedRepresentation j).ρ (hc j)) = k := by
    let e := (fl.compGradedEquiv p j).trans (FiniteTensorFiltration.compCongr (hgraded j).some p)
    have hj := compatible_of_surjective e.toIntertwiningMap e.surjective (hc j)
    exact (repLength_congr (centralCoindEquiv Z φ hZ ω (hc j) hj e)).trans (hcount (E j) hj)
  have hm : (m : ℕ∞) = ∏ i, repLength (A i).ρ := by
    have hcard : m = ∏ i, r i := by
      simpa only [Fintype.card_fin, Fintype.card_pi] using Fintype.card_congr E
    rw [hcard, Nat.cast_prod]
    exact Finset.prod_congr rfl fun i _ => (repLength_eq_of_hasSimpleFactors (s i) (hs i)).symm
  refine hlen.trans ?_
  calc
    _ = ∑ _ : Fin m, (k : ℕ∞) := Finset.sum_congr rfl fun j _ => hgrade j
    _ = k * (m : ℕ∞) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    _ = _ := congrArg (fun z : ℕ∞ => (k : ℕ∞) * z) hm

end CentralCoinduction

section RefinedLength

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}

set_option backward.isDefEq.respectTransparency.types false in
private theorem exists_leviCenterCharacter [NeZero n] (B : BlockShape r)
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (A : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (hA : letI := D.topology; A.obj.IsIrreducible) :
    letI := D.topology
    ∃ χ : Subgroup.center σ.Extension →* ℂˣ,
      ∀ (z : Subgroup.center σ.Extension) (v : A.obj),
        A.obj.representation ⟨z, center_le_leviPreimage B σ z.property⟩ v = (χ z : ℂ) • v := by
  let := D.topology
  let := D.isTopologicalGroup
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let := LocalFieldTopology.t2Space F
  let := LocalFieldTopology.generalLinear_t2Space F r
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  let := D.t2Space
  let := D.locallyCompactSpace
  let := D.totallyDisconnectedSpace
  let := sigmaCompactSpace_localCover σ D
  have hclosed : IsClosed (leviPreimage B σ : Set σ.Extension) :=
    (B.isClosed_leviSubgroup F).preimage D.continuous_projection
  let := hclosed.locallyCompactSpace
  let := hclosed.sigmaCompactSpace
  let Z := coveredLeviAmbientCenter B σ
  obtain ⟨χ, hχ⟩ := (Renard.Smooth.centralCharacter.{u, u, u} (leviPreimage B σ) Z
    (coveredLeviAmbientCenter_le_center B σ)).1 A.obj A.obj.representation A.obj.isSmooth hA
  exact ⟨χ.comp (coveredLeviAmbientCenterEquiv B σ).symm.toMonoidHom,
    fun z v => hχ ((coveredLeviAmbientCenterEquiv B σ).symm z) v⟩

variable (B : BlockShape r) (S : BlockRefinement B)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hn : (n : F) ≠ 0) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) (B.leviEmbedding F))
  (hB : 0 < B.length)
  (ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
  (π : ∀ i : Fin B.length, letI := (D (B.size i)).topology
    GenuineSmoothRep.{u, u, u} (inl ((K (B.size i)).pointwiseMul (determinantTwist H c))) ε)

set_option quotPrecheck false

local notation "G" => fun s => (K s).pointwiseMul (determinantTwist H c)
local notation "σ₀" => (G) r
local notation "C" => B.flatten S
local notation "L" => leviPreimage C σ₀
local notation "Z" => coveredLeviAmbientCenter C σ₀
local notation "Z₀" => coveredLeviAmbientCenter B σ₀
local notation "N₀" => coveredLeviPowerSubgroup B n σ₀
local notation "N̂" => blockCoverPowerSubgroup B n (fun i => K (B.size i)) H c
local notation "Ẑ" => Subgroup.pi Set.univ fun i => Subgroup.center ((G) (B.size i)).Extension
local notation "Mᵢ" => fun i => leviPreimage (S i) ((G) (B.size i))
local notation "M" => Subgroup.pi Set.univ Mᵢ
local notation "Q" => (N̂).subgroupOf M
local notation "φ" => fineLeviPowerMap B S K H c m hB
local notation "ωZ" => coveredLeviCenterCharacter C σ₀ ω
local notation "Yᵢ" => fun i =>
  ((kpNormalizedJacquet ((G) (B.size i)) (D (B.size i)) hn ε (S i)).obj (π i)).obj
local notation "Y" => FiniteTensor.external (fun i => ((Yᵢ) i).representation)
local notation "pQ" => (FiniteTensor.productSubgroupCoordinates Mᵢ).comp (Q).subtype

variable
  (mᵢ : ∀ i, NormalizedTwoCocycle.MapData (blockLeviCocycle (S i) (fun j => K ((S i).size j)) H c)
    ((K (B.size i)).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) ((S i).leviEmbedding F))
  (m₀ : NormalizedTwoCocycle.MapData
    (blockLeviCocycle (B.flatten S) (fun k => K ((B.flatten S).size k)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) ((B.flatten S).leviEmbedding F))
  (hG : ∀ (s : ℕ) (t v : Fin s → Fˣ),
    (K s).pointwiseMul (determinantTwist H c) (diagonalUnits t, diagonalUnits v) =
      torusPairing H c t v)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)
  (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ v : Fˣ, v ^ n = a)
  (hpower : coveredLeviPowerSubgroup (B.flatten S) n
    ((K r).pointwiseMul (determinantTwist H c)) ≤ (fineLeviPowerMap B S K H c m hB).range)

variable (P : ∀ i : Fin B.length,
  KPGenuineLeviSmoothRep.{u, u} ((K (B.size i)).pointwiseMul (determinantTwist H c))
    (D (B.size i)).topology ε (S i))

local notation "YP" =>
  (FiniteTensor.external (fun i => (P i).obj.representation)).comp pQ

set_option maxHeartbeats 500000 in
include hn mᵢ m₀ hG hskew hrad hpower in
private theorem repLength_refinedPowerCentralCoinduction_of_irreducible (hr : 0 < r)
    (hωε : ∀ a, ω ⟨inl σ₀ a, (σ₀).inl_mem_center a⟩ = ε.val a)
    (hP : ∀ i, letI := (D (B.size i)).topology; (P i).obj.IsIrreducible)
    (k : ℕ) (hk : k * k = (Z₀ ⊔ N₀).index * (Ẑ ⊔ N̂).index)
    (hY : letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
      CentralDescentCompatible Z φ ωZ YP) :
    letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
    repLength (refinedPowerCentralCoinduction B S K H c m hB ω YP hY) = k := by
  let : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  choose ωᵢ hωᵢ using fun i =>
    exists_leviCenterCharacter (S i) ((G) (B.size i)) (D (B.size i)) ε (P i) (hP i)
  have hcount := exists_repLength_refinedPowerCentralCoinduction_eq B S K H c m hB ω hn ε D
    mᵢ m₀ hG hskew hrad hpower P hr hωε hP ωᵢ hωᵢ hY
  exact hcount.elim fun l hl =>
    hl.1.trans (congrArg (fun x : ℕ => (x : ℕ∞)) (Nat.mul_self_inj.mp (hl.2.trans hk.symm)))

set_option maxHeartbeats 500000 in
include hn mᵢ m₀ hG hskew hrad hpower in
private theorem repLength_refinedPowerCentralCoinduction_of_filtrations (hr : 0 < r)
    (hωε : ∀ a, ω ⟨inl σ₀ a, (σ₀).inl_mem_center a⟩ = ε.val a)
    (rr : Fin B.length → ℕ)
    (s : letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
      ∀ i, ObjectRepFiltration (Rep.of (P i).obj.representation) (rr i))
    (hs : ∀ i, (s i).HasSimpleFactors)
    (k : ℕ) (hk : k * k = (Z₀ ⊔ N₀).index * (Ẑ ⊔ N̂).index)
    [(Z ⊔ (φ).range).Normal]
    (hY : letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
      CentralDescentCompatible Z φ ωZ YP) :
    letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
    repLength (refinedPowerCentralCoinduction B S K H c m hB ω YP hY) =
      k * ∏ i, repLength (P i).obj.representation := by
  let : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  let hZ := coveredLeviAmbientCenter_le_center C σ₀
  refine repLength_centralCoind_external_eq hZ (fun i => Rep.of (P i).obj.representation)
    rr s hs pQ k hY ?_
  intro j hj
  let Gr (i : Fin B.length) := (s i).gradedRepresentation (j i)
  have hsmooth (i : Fin B.length) : IsSmooth (Gr i).ρ :=
    ObjectRepFiltration.isSmooth_gradedRepresentation (s i) (P i).obj.isSmooth (j i)
  let A (i : Fin B.length) : SmoothRep.{0, u, u} ℂ ((Mᵢ) i) := SmoothRep.of (Gr i).ρ (hsmooth i)
  have hsub (i : Fin B.length) : (A i).IsSubquotient (P i).obj :=
    SmoothRep.isSubquotient_iff_representation.mpr
      (WeylBranchPieces.isSubquotient_gradedRepresentation (s i) (j i))
  let J (i : Fin B.length) :
      KPGenuineLeviSmoothRep.{u, u} ((G) (B.size i)) (D (B.size i)).topology ε (S i) :=
    ⟨A i, GenuineSmoothRep.property_of_subquotient _ ε (hsub i) (P i).property⟩
  have hJ (i : Fin B.length) : (J i).obj.IsIrreducible := hs i (j i)
  exact repLength_refinedPowerCentralCoinduction_of_irreducible B S K H c hn ε D
    m hB ω mᵢ m₀ hG hskew hrad hpower J hr hωε hJ k hk hj

set_option maxHeartbeats 400000 in
include hn mᵢ m₀ hG hskew hrad hpower in
private theorem repLength_refinedPowerCentralCoinduction_of_finiteLength (hr : 0 < r)
    (hωε : ∀ a, ω ⟨inl σ₀ a, (σ₀).inl_mem_center a⟩ = ε.val a)
    (hP : ∀ i, letI := (D (B.size i)).topology; (P i).obj.HasFiniteLength)
    (k : ℕ) (hk : k * k = (Z₀ ⊔ N₀).index * (Ẑ ⊔ N̂).index)
    [(Z ⊔ (φ).range).Normal]
    (hY : letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
      CentralDescentCompatible Z φ ωZ YP) :
    letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
    repLength (refinedPowerCentralCoinduction B S K H c m hB ω YP hY) =
      k * ∏ i, repLength (P i).obj.representation := by
  let : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  choose rr s hs using fun i => Parabolic.exists_hasSimpleFactors_of_hasFiniteLength (P i).obj (hP i)
  exact repLength_refinedPowerCentralCoinduction_of_filtrations B S K H c hn ε D m hB ω
    mᵢ m₀ hG hskew hrad hpower P hr hωε rr s hs k hk hY

variable (τ : letI := (D r).topology
  GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion B
    ((K r).pointwiseMul (determinantTwist H c))) ε)

local notation "X" => ((refinedCoveredFineJacquetFunctor B S σ₀ (D r) hn).obj τ.obj).representation

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency.types false in
include mᵢ m₀ hG hskew hrad hpower in
private theorem repLength_refinedCoveredFineJacquet_eq (hr : 0 < r)
    (hπ : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (hτ : IsGenuineMetaplecticTensorProduct B n σ₀ hn (D r) ε (fun i => K (B.size i)) H c m
      (fun a => Subtype.ext a.property) (fun i => D (B.size i)) hB π ω τ) :
    (letI := (D r).topology; repLength X) =
      ∏ i : Fin B.length, (letI := (D (B.size i)).topology; repLength ((Yᵢ) i).representation) := by
  let : TopologicalSpace (σ₀).Extension := (D r).topology
  let : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  have hωε (a : rootsOfUnity n F) : ω ⟨inl σ₀ a, (σ₀).inl_mem_center a⟩ = ε.val a := by
    obtain ⟨v, hv⟩ := FiniteIndexRestriction.exists_ne_zero _ hτ.1
    exact Units.ext (smul_left_injective ℂ hv
      ((hτ.2.1 ⟨inl σ₀ a, (σ₀).inl_mem_center a⟩ v).symm.trans (τ.property a v)))
  have hX (z : Z) (v : (refinedCoveredFineJacquetFunctor B S σ₀ (D r) hn).obj τ.obj) :
      X z v = (ωZ z : ℂ) • v := by
    let z₀ := coveredLeviAmbientCenterEquiv C σ₀ z
    let e := refinedCoveredJacquetCoinvariantEquiv B S σ₀ (D r) hn τ.obj
    have he := IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap
      (refinedJacquetCenterElement B S σ₀ z₀) v
    have hc := refinedCoveredJacquet_center_smul B S σ₀ (D r) hn τ.obj z₀
      (ω z₀ : ℂ) (hτ.2.1 z₀) (e v)
    exact e.injective (he.trans (hc.trans (map_smul e.toLinearEquiv (ω z₀ : ℂ) v).symm))
  have hXcompat : CentralDescentCompatible Z φ ωZ ((X).comp φ) :=
    compatible_of_scalars fun q hq v => hX ⟨φ q, hq⟩ v
  let d := (Z₀ ⊔ N₀).index
  have hd : (Z ⊔ (φ).range).index = d := index_sup_range_fineLeviPowerMap_eq B S K H c m hB
  have hcomm (x y : L) : x * y * x⁻¹ * y⁻¹ ∈ Z ⊔ (φ).range :=
    Subgroup.mem_sup_right (hpower (commutatorElement_mem_coveredLeviPowerSubgroup C n σ₀ x y))
  have : (Z ⊔ (φ).range).Normal := CommutatorTwistModel.normal_of_commutator_mem _ hcomm
  have : (coveredLeviPowerSubgroup C n σ₀).FiniteIndex :=
    coveredLeviPowerSubgroup_finiteIndex C n σ₀ hn
  have : (Z ⊔ (φ).range).FiniteIndex := Subgroup.finiteIndex_of_le (hpower.trans le_sup_right)
  have hd0 : d ≠ 0 := hd ▸ Subgroup.index_ne_zero_of_finite (H := Z ⊔ (φ).range)
  let hZ := coveredLeviAmbientCenter_le_center C σ₀
  have ht := nonempty_centralCoind_comp_equiv_pi Z φ hZ ωZ X hX hcomm
    (nonempty_equiv_twist_fineLevi_of_center B S K H c m hB ω hn ε m₀ hG hskew hrad hpower
      hr hωε X hX) hXcompat
  have hXlen : repLength (centralCoind Z φ hZ ωZ ((X).comp φ) hXcompat) = d * repLength X :=
    (repLength_congr ht.some).trans ((repLength_piRepresentation_const _ _).trans
      (congrArg (fun a : ℕ => (a : ℕ∞) * repLength X) hd))
  obtain ⟨k, hk, hsq, he⟩ := exists_piRepresentation_equiv_coarseLeviPowerMap
    K H c B m hB hn ε D hG hskew hrad π ω τ hr hπ hτ
  let e := jacquetPowerEquiv B S K hn H c ε D m hB π τ k d he.some
  have hpi := CentralDescentCompatible.pi (fun _ : Fin k => (X).comp φ) (fun _ => hXcompat)
  have hp := compatible_of_surjective e.toIntertwiningMap e.surjective hpi
  have hYcompat : CentralDescentCompatible Z φ ωZ ((Y).comp pQ) :=
    compatible_of_surjective (piProj (fun _ : Fin d => (Y).comp pQ) ⟨0, Nat.pos_of_ne_zero hd0⟩)
      (fun y => ⟨fun _ => y, rfl⟩) hp
  let J (i : Fin B.length) := (kpNormalizedJacquet ((G) (B.size i)) (D (B.size i)) hn ε (S i)).obj (π i)
  have hfin (i : Fin B.length) : (J i).obj.HasFiniteLength :=
    kpNormalizedJacquet_hasFiniteLength_of_isIrreducible ((G) (B.size i)) (D (B.size i)) hn ε
      (S i) (π i) (hπ i)
  have hYlen := repLength_refinedPowerCentralCoinduction_of_finiteLength B S K H c hn ε D m hB ω
    mᵢ m₀ hG hskew hrad hpower J hr hωε hfin k hsq hYcompat
  exact eq_of_scaled_lengths k d hk.ne' hd0 hXlen hYlen
    (repLength_centralCoind_powers hZ k d hXcompat hYcompat e)

end RefinedLength

set_option maxHeartbeats 650000 in
/-- The length of the normalized relative Jacquet module of a metaplectic tensor product
is the product of the lengths of the normalized Jacquet modules of its blocks. -/
theorem kpMetaplecticTensorJacquetLength : KPMetaplecticTensorJacquetLengthStatement.{u} := by
  intro F _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε r B hB S m π ω τ hπ hτ
  have hr : 0 < r := hB.trans_le B.length_le
  have hS (i : Fin B.length) : 0 < (S i).length :=
    CuspidalSupport.length_pos_of_pos (S i) (B.positive i)
  have hC : 0 < (B.flatten S).length := CuspidalSupport.length_pos_of_pos _ hr
  let m' := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hr B
  let mᵢ := fun i => kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (B.positive i) (S i)
  let m₀ := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hr (B.flatten S)
  have hm' : ∀ g, m'.cochain g = 1 := fun _ => rfl
  have hmᵢ : ∀ i g, (mᵢ i).cochain g = 1 := fun _ _ => rfl
  have hm₀ : ∀ g, m₀.cochain g = 1 := fun _ => rfl
  have hpower := coveredLeviPowerSubgroup_le_range_fineLeviPowerMap B S K H c m' hB
    mᵢ m₀ hS hC hm' hmᵢ hm₀
  have hτ' := (isGenuineMetaplecticTensorProduct_iff_of_comparison B n (G r) hn (D r) ε
    (fun i => K (B.size i)) H c m m' hA (fun i => D (B.size i)) hB π ω τ).mp hτ
  exact repLength_refinedCoveredFineJacquet_eq B S K H c hn ε D m' hB ω π mᵢ m₀
    (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ) (kpHilbertPairing_skew hζ H hH)
    (kpHilbertPairing_radical hζ H hH) hpower τ hr hπ hτ'

end Langlands.KazhdanPatterson
