import Langlands.HarmonicAnalysis.Distribution.PrincipalCharacter
import Langlands.HarmonicAnalysis.Distribution.PrincipalDistributionDescent
import Langlands.Group.GL.LeviCentralQuotientMeasure

/-! # Principal descent with a character and support on single orbits -/

noncomputable section
open Function MeasureTheory Topology Set
open Langlands.Hecke.TestFunction (pullback pullback_apply characteristic characteristic_apply
  isCompact_support isClopen_support)
namespace Langlands.HarmonicAnalysis.Distribution
open SchwartzBruhat
open scoped Pointwise

universe u v w z
namespace PrincipalCharacter
set_option maxHeartbeats 800000

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {B : Type v} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  [T2Space B] [LocallyCompactSpace B] [TotallyDisconnectedSpace B]
  [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
  {X : Type w} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
  {Y : Type z} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
  (db : Measure B) [db.IsHaarMeasure] [db.IsMulRightInvariant]
  (j : B →* G) (hj : IsClosedEmbedding j)
  (β : B → Y ≃ₜ Y) (hβ : Continuous (fun p : B × Y => β p.1 p.2))
  (hOne : ∀ y, β 1 y = y) (hMul : ∀ a b y, β (a * b) y = β a (β b y))
  (π : G × Y → X) (hπ : Continuous π) (ho : IsOpenMap π) (hcl : IsClosed (range π))
  (hFib : ∀ p q, π p = π q ↔ ∃ b : B, q = (p.1 * j b, β b⁻¹ p.2))

abbrev right (b : B) := (Homeomorph.mulRight (j b)).prodCongr (β b⁻¹)

abbrev left (Y : Type z) [TopologicalSpace Y] (k : G) :=
  (Homeomorph.mulLeft k).prodCongr (Homeomorph.refl Y)

omit [T2Space B] [LocallyCompactSpace B] [TotallyDisconnectedSpace B]
  [SecondCountableTopology B] [TotallyDisconnectedSpace X] [db.IsMulRightInvariant] in
include hj hβ hOne hMul hπ ho hcl hFib in
theorem averaging :
    ∃ (P : SchwartzBruhat (G × Y) →ₗ[ℂ] SchwartzBruhat X)
      (l : SchwartzBruhat X →ₗ[ℂ] SchwartzBruhat (G × Y)),
      (∀ a p, P a (π p) = ∫ b, a (right j β b p) ∂db) ∧
      ∀ f p, P (l f) (π p) = f (π p) := by
  have : LocallyCompactSpace (range π) := hcl.locallyCompactSpace
  let π' := rangeFactorization π
  have h' : ∀ p q, π' p = π' q ↔ ∃ b : B, q = (p.1 * j b, β b⁻¹ p.2) :=
    fun p q => Subtype.ext_iff.trans (hFib p q)
  obtain ⟨Q,hs,hQ⟩ := exists_principalProductAveraging j hj β hβ hOne hMul π'
    (hπ.subtype_mk _) (ho.subtype_mk _) rangeFactorization_surjective h' db
  obtain ⟨r,hr⟩ := Q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let E := extendZero ho.isOpen_range
  refine ⟨E.comp Q,r.comp (restrictClosed hcl),fun a p => ?_, fun f p => ?_⟩
  · exact (extendZero_apply_subtype ho.isOpen_range (Q a) (π' p)).trans (hQ a p.1 p.2)
  · let k := restrictClosed hcl f
    have he : Q (r k) = k := LinearMap.congr_fun hr k
    exact (extendZero_apply_subtype ho.isOpen_range (Q (r k)) (π' p)).trans
      (congrArg (fun t : SchwartzBruhat (range π) => t (π' p)) he)

omit [T2Space G] [T2Space B] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [LocallyCompactSpace B]
  [TotallyDisconnectedSpace B] [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
  [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] in
include hj hβ in
private theorem kernel_test (a t : SchwartzBruhat (G × Y)) :
    ∃ k : SchwartzBruhat ((G × Y) × B), ∀ p b, k (p,b) = a p * t (right j β b p) := by
  let L := j ⁻¹' ((Prod.fst '' Function.support a)⁻¹ * (Prod.fst '' Function.support t))
  have hL : IsCompact L := hj.isCompact_preimage
    (((isCompact_support a).image continuous_fst).inv.mul ((isCompact_support t).image continuous_fst))
  have h : Continuous fun z : (G × Y) × B => right j β z.2 z.1 :=
    (continuous_fst.fst.mul (hj.continuous.comp continuous_snd)).prodMk
      (hβ.comp (continuous_snd.inv.prodMk continuous_fst.snd))
  refine ⟨⟨fun z => a z.1 * t (right j β z.2 z.1),
    (a.locallyConstant.comp_continuous continuous_fst).mul (t.locallyConstant.comp_continuous h),
    ?_⟩,fun _ _ => rfl⟩
  refine HasCompactSupport.intro ((isCompact_support a).prod hL) ?_
  rintro ⟨p,b⟩ hp
  by_cases ha : a p = 0
  · exact mul_eq_zero_of_left ha _
  · refine mul_eq_zero_of_right _ ?_
    by_contra ht
    exact hp ⟨ha, p.1⁻¹, Set.inv_mem_inv.mpr ⟨p,ha,rfl⟩, p.1 * j b,
      ⟨right j β b p,ht,rfl⟩, inv_mul_cancel_left _ _⟩

omit [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
  [db.IsMulRightInvariant] [SecondCountableTopology B] in
include hj hβ in
private theorem product_average
    (P : SchwartzBruhat (G × Y) →ₗ[ℂ] SchwartzBruhat X)
    (hP : ∀ a p, P a (π p) = ∫ b, a (right j β b p) ∂db)
    (D : Distribution (G × Y)) (a t : SchwartzBruhat (G × Y)) :
    ∃ (f : SchwartzBruhat (G × Y)) (k : B → SchwartzBruhat (G × Y)),
      (∀ p, f p = a p * P t (π p)) ∧ (∀ b p, k b p = a p * t (right j β b p)) ∧
      D f = ∫ b, D (k b) ∂db := by
  obtain ⟨k,hk⟩ := kernel_test j hj β hβ a t
  refine ⟨partialApplySnd (ofMeasure db) k, sliceFst k,fun p => ?_, fun b p => hk p b, ?_⟩
  · rw [hP, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall (hk p))
  · exact (TensorProductProof.fubini _ _ D (ofMeasure db) k).2

omit [LocallyCompactSpace X] [TotallyDisconnectedSpace X] in
include hj hβ hOne hMul hπ ho in
theorem kills
    (P : SchwartzBruhat (G × Y) →ₗ[ℂ] SchwartzBruhat X)
    (l : SchwartzBruhat X →ₗ[ℂ] SchwartzBruhat (G × Y))
    (hP : ∀ a p, P a (π p) = ∫ b, a (right j β b p) ∂db)
    (hl : ∀ f p, P (l f) (π p) = f (π p))
    (D : Distribution (G × Y)) (hD : ∀ b, pushforward (right j β b) D = D)
    (Z : Set (G × Y)) (hs : D ∈ supportedOn Z)
    (a : SchwartzBruhat (G × Y)) (ha : ∀ p ∈ Z, P a (π p) = 0) : D a = 0 := by
  have hc := (isCompact_support a).image hπ
  let t := l (characteristic ⟨hc.isClosed,ho _ (isClopen_support a).isOpen⟩ hc)
  obtain ⟨f,k,hf,hk,ef⟩ := product_average db j hj β hβ π P hP D a t
  obtain ⟨f',k',hf',hk',ef'⟩ := product_average db j hj β hβ π P hP D t a
  have eq : a = f := by
    ext p
    rw [hf]
    by_cases h : a p = 0
    · rw [h,zero_mul]
    · unfold t
      rw [hl]
      change a p = a p * (π '' Function.support a).indicator (fun _ => (1 : ℂ)) (π p)
      rw [indicator_of_mem (mem_image_of_mem π h),mul_one]
  have hsymm (b : B) : D (k b) = D (k' b⁻¹) := by
    have e : k b = pullback (right j β b) (k' b⁻¹) := by
      ext p
      rw [hk,pullback_apply,hk']
      have hh : right j β b⁻¹ (right j β b p) = p := by
        change (p.1 * j b * j b⁻¹, β b⁻¹⁻¹ (β b⁻¹ p.2)) = p
        rw [map_inv,mul_inv_cancel_right,inv_inv,← hMul,mul_inv_cancel,hOne]
      rw [hh,mul_comm]
    rw [e,← pushforward_apply,hD]
  have : db.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant db
  rw [eq,ef,show (fun b => D (k b)) = (fun b => D (k' b⁻¹)) from funext hsymm,
    integral_inv_eq_self (fun b => D (k' b)),← ef']
  exact hs f' fun p hp => by rw [hf',ha p hp,mul_zero]

omit [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B] [LocallyCompactSpace B]
  [TotallyDisconnectedSpace B] [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
  [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] in
include hMul in
theorem project (N : Subgroup B) [Finite (B ⧸ N)] (χ : B →* ℂˣ) :
    ∃ A : Module.End ℂ (SchwartzBruhat Y),
      (∀ y, ∀ S ∈ supportedOn (range fun b => β b y),
        (∀ b ∈ N, pushforward (β b) S = (χ b : ℂ) • S) →
          S.comp A ∈ supportedOn (range fun b => β b y) ∧
          ∀ b, pushforward (β b) (S.comp A) = (χ b : ℂ) • S.comp A) ∧
      (∀ S : Distribution Y, (∀ b, pushforward (β b) S = (χ b : ℂ) • S) → S.comp A = S) := by
  classical
  let _ := Fintype.ofFinite (B ⧸ N)
  let n := (Fintype.card (B ⧸ N) : ℂ)
  let A : Module.End ℂ (SchwartzBruhat Y) :=
    n⁻¹ • ∑ q : B ⧸ N, (χ q.out : ℂ)⁻¹ • (pullback (β q.out)).toLinearMap
  have ev (S : Distribution Y) (f : SchwartzBruhat Y) :
      S (A f) = n⁻¹ * ∑ q : B ⧸ N, (χ q.out : ℂ)⁻¹ * S (pullback (β q.out) f) := by
    simp only [A, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, smul_eq_mul, map_sum,
      LinearEquiv.coe_coe]
  refine ⟨A,?_,?_⟩
  · intro y S hs hc
    constructor
    · intro f hf
      rw [LinearMap.comp_apply,ev]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun q _ => mul_eq_zero_of_right _ ?_)
      apply hs
      rintro _ ⟨b,rfl⟩
      exact hf _ ⟨q.out * b,hMul _ _ _⟩
    · intro b
      ext f
      let F (g : B) := (χ g : ℂ)⁻¹ * S (pullback (β g) f)
      have h (g : B) (a : N) : F (g * a) = F g := by
        have eq : pullback (β (g * a)) f = pullback (β a) (pullback (β g) f) := by
          ext z
          simp only [pullback_apply,hMul]
        unfold F
        rw [eq, ← pushforward_apply, hc _ a.property, LinearMap.smul_apply,smul_eq_mul,
          map_mul, Units.val_mul,mul_inv, mul_assoc,inv_mul_cancel_left₀ (χ a).ne_zero]
      have rep (q : B ⧸ N) : F ((b • q : B ⧸ N).out) = F (b * q.out) := by
        have eq : (b • q : B ⧸ N) = ↑(b * q.out) := by
          exact congrArg (fun t : B ⧸ N => b • t) (QuotientGroup.out_eq' q).symm
        obtain ⟨a,ha⟩ := QuotientGroup.mk_out_eq_mul (s := N) (b * q.out)
        rw [eq,ha,h]
      change S (A (pullback (β b) f)) = (χ b : ℂ) * S (A f)
      rw [ev,ev,mul_left_comm (χ b : ℂ)]
      apply congrArg (n⁻¹ * ·)
      rw [Finset.mul_sum]
      apply Fintype.sum_equiv (MulAction.toPerm b : Equiv.Perm (B ⧸ N))
      intro q
      change _ = (χ b : ℂ) * F ((b • q : B ⧸ N).out)
      have eq : pullback (β q.out) (pullback (β b) f) = pullback (β (b * q.out)) f := by
        ext z
        simp only [pullback_apply,hMul]
      rw [rep,eq]
      unfold F
      rw [map_mul,Units.val_mul,mul_inv,← mul_assoc,← mul_assoc,mul_inv_cancel₀ (χ b).ne_zero,one_mul]
  · intro S hc
    ext f
    change S (A f) = _
    rw [ev]
    have hn : n ≠ 0 := by unfold n; exact_mod_cast Fintype.card_ne_zero
    simp only [← pushforward_apply,hc,LinearMap.smul_apply,smul_eq_mul,
      inv_mul_cancel_left₀ (Units.ne_zero _),Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hn _

section Weighted
variable [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure]
  (ω : G →* ℂˣ) (hω : IsLocallyConstant ω)

def twist (Y : Type z) [TopologicalSpace Y] : Module.End ℂ (SchwartzBruhat (G × Y)) :=
  multiplyTest ⟨fun p => (ω p.1 : ℂ),
    (hω.comp_continuous continuous_fst).comp (fun z : ℂˣ => (z : ℂ))⟩

def untwist (Y : Type z) [TopologicalSpace Y] : Module.End ℂ (SchwartzBruhat (G × Y)) :=
  multiplyTest ⟨fun p => (ω p.1 : ℂ)⁻¹,
    (hω.comp_continuous continuous_fst).comp (fun z : ℂˣ => (z : ℂ)⁻¹)⟩

def integrate : SchwartzBruhat (G × Y) →ₗ[ℂ] SchwartzBruhat Y :=
  (partialApplyFst (ofMeasure dg)).comp (untwist ω hω Y)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [LocallyCompactSpace Y]
  [TotallyDisconnectedSpace Y] in
theorem integrate_apply (a : SchwartzBruhat (G × Y)) (y : Y) :
    integrate dg ω hω a y = ∫ g, (ω g : ℂ)⁻¹ * a (g,y) ∂dg := rfl

omit [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [LocallyCompactSpace Y]
  [TotallyDisconnectedSpace Y] in
theorem integrate_left (k : G) (a : SchwartzBruhat (G × Y)) :
    integrate dg ω hω (pullback (left Y k) a) = (ω k : ℂ) • integrate dg ω hω a := by
  ext y
  change _ = (ω k : ℂ) * integrate dg ω hω a y
  rw [integrate_apply, integrate_apply,
    ← integral_mul_left_eq_self (fun g => (ω g : ℂ)⁻¹ * a (g,y)) k, ← integral_const_mul]
  congr 1
  funext g
  rw [map_mul,Units.val_mul,mul_inv,← mul_assoc,← mul_assoc,mul_inv_cancel₀ (ω k).ne_zero,one_mul]
  rfl

omit [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [LocallyCompactSpace Y]
  [TotallyDisconnectedSpace Y] in
theorem integrate_right [dg.IsMulRightInvariant] (k : G) (e : Y ≃ₜ Y)
    (a : SchwartzBruhat (G × Y)) :
    integrate dg ω hω (pullback ((Homeomorph.mulRight k).prodCongr e) a) =
      (ω k : ℂ) • pullback e (integrate dg ω hω a) := by
  ext y
  change _ = (ω k : ℂ) * integrate dg ω hω a (e y)
  rw [integrate_apply, integrate_apply,
    ← integral_mul_right_eq_self (fun g => (ω g : ℂ)⁻¹ * a (g,e y)) k, ← integral_const_mul]
  congr 1
  funext g
  rw [map_mul,Units.val_mul,mul_comm (ω g : ℂ),mul_inv,← mul_assoc,← mul_assoc,
    mul_inv_cancel₀ (ω k).ne_zero,one_mul]
  rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] in
theorem integrate_onto (f : SchwartzBruhat Y) :
    ∃ a, integrate dg ω hω a = f ∧ ∀ y, f y = 0 → ∀ g : G, a (g,y) = 0 := by
  obtain ⟨U, hUc, hU, h1, _⟩ := Langlands.HarmonicAnalysis.exists_compact_clopen
    (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : G))
  let c := characteristic hU hUc
  have hc : ofMeasure dg c ≠ 0 :=
    RenardHaar.ofMeasure_characteristic_ne_zero dg hU hUc ⟨1, h1⟩
  let t := (ofMeasure dg c)⁻¹ • c
  have ht : ofMeasure dg t = 1 := by
    unfold t
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hc]
  let a := SchwartzBruhat.tensor t f
  refine ⟨twist ω hω Y a,?_,?_⟩
  · have h : untwist ω hω Y (twist ω hω Y a) = a := by
      ext p
      exact inv_mul_cancel_left₀ (ω p.1).ne_zero (a p)
    change partialApplyFst _ (untwist ω hω Y (twist ω hω Y a)) = f
    rw [h, partialApplyFst_tensor,ht,one_smul]
  · intro y hy g
    change (ω g : ℂ) * (t g * f y) = 0
    rw [hy,mul_zero,mul_zero]

theorem factor (D : Distribution (G × Y))
    (hc : ∀ k, pushforward (left Y k) D = (ω k : ℂ) • D) :
    ∃ S : Distribution Y, ∀ a, D a = S (integrate dg ω hω a) := by
  let E := D.comp (twist ω hω Y)
  have hE : IsLeftInvariantInFirstFactor E := by
    intro k
    ext a
    have eq : pullback (left Y k) (twist ω hω Y a) =
        (ω k : ℂ) • twist ω hω Y (pullback (left Y k) a) := by
      ext p
      change (ω (k * p.1) : ℂ) * a (k * p.1,p.2) =
        (ω k : ℂ) * ((ω p.1 : ℂ) * a (k * p.1,p.2))
      rw [map_mul,Units.val_mul,mul_assoc]
    change D (twist ω hω Y (pullback (left Y k) a)) = D (twist ω hω Y a)
    apply mul_left_cancel₀ (ω k).ne_zero
    rw [← smul_eq_mul,← map_smul,← eq,← pushforward_apply,hc]
    rfl
  obtain ⟨S,hS,-⟩ := haarTensorFactorization dg E hE
  refine ⟨S,fun a => ?_⟩
  have eq : twist ω hω Y (untwist ω hω Y a) = a := by
    ext p
    exact mul_inv_cancel_left₀ (ω p.1).ne_zero (a p)
  calc
    D a = E (untwist ω hω Y a) := (congrArg D eq).symm
    _ = _ := by rw [hS]; exact (TensorProductProof.fubini _ _ (ofMeasure dg) S _).2
end Weighted

end PrincipalCharacter

open PrincipalCharacter
set_option maxHeartbeats 1500000 in
theorem principalCharacter : PrincipalCharacterStatement.{u,v,w,z} := by
  intro G _ _ _ _ _ _ _ _ _ B _ _ _ _ _ _ _ _ _ X _ _ _ _ Y _ _ _ _
    dg _ _ db _ _ j hj N fin ω hω α β hβ hOne hMul π hπ ho hcl hLeft hFib
  obtain ⟨P,l,hP,hl⟩ := averaging db j hj β hβ hOne hMul π hπ ho hcl hFib
  let R : SchwartzBruhat (G × Y) →ₗ[ℂ] SchwartzBruhat Y := integrate dg ω hω
  obtain ⟨A,hA,hfix⟩ := project β hMul N (ω.comp j)
  have hleft (k : G) (a : SchwartzBruhat (G × Y)) (p : G × Y) :
      P (pullback (left Y k) a) (π p) = P a (π (left Y k p)) := by
    rw [hP,hP]
    congr 1
    funext b
    change a (k * (p.1 * j b),β b⁻¹ p.2) = a (k * p.1 * j b,β b⁻¹ p.2)
    rw [mul_assoc]
  have hright (b : B) (a : SchwartzBruhat (G × Y)) (p : G × Y) :
      P (pullback (right j β b) a) (π p) = P a (π p) := by
    rw [hP,hP,← integral_mul_right_eq_self (fun t => a (right j β t p)) b]
    congr 1
    funext t
    change a (p.1 * j t * j b,β b⁻¹ (β t⁻¹ p.2)) = a (p.1 * j (t * b),β (t * b)⁻¹ p.2)
    rw [map_mul,mul_assoc,mul_inv_rev,hMul]
  refine ⟨A.comp (R.comp l),fun y => ?_⟩
  let Z : Set (G × Y) := {p | p.2 ∈ range fun b => β b y}
  let O : Set X := range fun g => π (g,y)
  have hO : ∀ p ∈ Z, π p ∈ O := by
    rintro ⟨g,z⟩ (hz : z ∈ range fun b => β b y)
    obtain ⟨b,rfl⟩ := hz
    exact ⟨g * j b, ((hFib _ _).mpr ⟨b,by
      change (g * j b,y) = (g * j b,β b⁻¹ (β b y))
      rw [← hMul,inv_mul_cancel,hOne]⟩).symm⟩
  constructor
  · rintro S ⟨hs,hc⟩
    obtain ⟨hs',hc'⟩ := hA y S hs hc
    let U := S.comp A
    let D := U.comp R
    have hD : ∀ b, pushforward (right j β b) D = D := by
      intro b
      ext a
      change U (integrate dg ω hω (pullback (right j β b) a)) = U (R a)
      rw [integrate_right dg ω hω (j b) (β b⁻¹),map_smul,smul_eq_mul,← pushforward_apply]
      have hb : pushforward (β b⁻¹) U = (ω (j b⁻¹) : ℂ) • U := hc' b⁻¹
      rw [hb,LinearMap.smul_apply,smul_eq_mul,map_inv,map_inv,Units.val_inv_eq_inv_val,
        mul_inv_cancel_left₀ (ω (j b)).ne_zero]
    have hZ : D ∈ supportedOn Z := by
      intro a ha
      apply hs'
      intro z hz
      change integrate dg ω hω a z = 0
      rw [integrate_apply]
      simp only [show ∀ g : G, a (g,z) = 0 from fun g => ha _ hz,mul_zero,integral_zero]
    have hkill := kills db j hj β hβ hOne hMul π hπ ho P l hP hl D hD Z hZ
    constructor
    · intro f hf
      exact hkill (l f) fun p hp => (hl f p).trans (hf _ (hO p hp))
    · intro k
      ext f
      change D (l (pullback (α k) f)) = (ω k : ℂ) * D (l f)
      have he : D (l (pullback (α k) f)) = D (pullback (left Y k) (l f)) := by
        rw [← sub_eq_zero,← map_sub]
        apply hkill
        intro p _
        rw [map_sub,Submodule.coe_sub,Pi.sub_apply,hl,pullback_apply,hleft,hl]
        exact sub_eq_zero.mpr (congrArg f.val (hLeft k p.1 p.2).symm)
      rw [he]
      change U (integrate dg ω hω (pullback (left Y k) (l f))) = _
      rw [integrate_left,map_smul]
      rfl
  · rintro T ⟨hs,hc⟩
    have heq (f h : SchwartzBruhat X) (e : ∀ g, f (π (g,y)) = h (π (g,y))) : T f = T h := by
      rw [← sub_eq_zero,← map_sub]
      apply hs
      rintro _ ⟨g,rfl⟩
      exact sub_eq_zero.mpr (e g)
    let D := T.comp P
    have hD : ∀ k, pushforward (left Y k) D = (ω k : ℂ) • D := by
      intro k
      ext a
      change T (P (pullback (left Y k) a)) = (ω k : ℂ) * T (P a)
      refine (heq _ (pullback (α k) (P a)) ?_).trans (LinearMap.congr_fun (hc k) (P a))
      intro g
      rw [hleft,pullback_apply,← hLeft]
      rfl
    obtain ⟨S,hS⟩ := factor dg ω hω D hD
    have hcov (b : B) : pushforward (β b) S = ((ω.comp j) b : ℂ) • S := by
      ext f
      obtain ⟨a,rfl,-⟩ := integrate_onto dg ω hω f
      have eq : D (pullback (right j β b⁻¹) a) = D a :=
        heq _ _ (fun g => hright b⁻¹ a (g,y))
      rw [hS,hS,integrate_right dg ω hω (j b⁻¹) (β b⁻¹⁻¹),map_smul,smul_eq_mul,
        inv_inv,map_inv,map_inv,Units.val_inv_eq_inv_val,inv_mul_eq_iff_eq_mul₀ (ω (j b)).ne_zero] at eq
      exact eq
    refine ⟨S, ⟨?_,fun b _ => hcov b⟩,?_⟩
    · intro f hf
      obtain ⟨a,rfl,ha⟩ := integrate_onto dg ω hω f
      rw [← hS]
      apply hs
      rintro _ ⟨g,rfl⟩
      change P a (π (g,y)) = 0
      rw [hP]
      have hz (b : B) : a (right j β b (g,y)) = 0 := ha _ (hf _ ⟨b⁻¹,rfl⟩) (g * j b)
      simp only [hz,integral_zero]
    · ext f
      change T f = S.comp A (R (l f))
      rw [hfix S hcov]
      exact (heq _ _ (fun g => (hl f (g,y)).symm)).trans (hS (l f))

end Langlands.HarmonicAnalysis.Distribution
