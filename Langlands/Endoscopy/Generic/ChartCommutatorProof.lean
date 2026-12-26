import Langlands.Endoscopy.Generic.ChartCommutator
import Langlands.Endoscopy.Generic.TwistedLatticeProof

/-! # Quadratic conductors and commutators in an enlarged lattice -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory Filter Set Metric Tempered
open scoped Pointwise _root_.Topology commutatorElement Asymptotics
universe g w
namespace ChartCommutator

section Character
variable {G : Type g} [Group G] {A : Type w} [NormedRing A]

private theorem bound (ρ : G →* A) (x y : G) :
    ‖ρ ⁅x,y⁆ - 1‖ ≤ (2 * ‖ρ x - 1‖ * ‖ρ y - 1‖) * ‖ρ x⁻¹‖ * ‖ρ y⁻¹‖ := by
  have he : ρ ⁅x,y⁆ - 1 =
      ((ρ x - 1) * (ρ y - 1) - (ρ y - 1) * (ρ x - 1)) * ρ x⁻¹ * ρ y⁻¹ := by
    rw [show (ρ x - 1) * (ρ y - 1) - (ρ y - 1) * (ρ x - 1) = ρ x * ρ y - ρ y * ρ x by
      noncomm_ring, sub_mul,sub_mul,← map_mul,← map_mul,← map_mul,← map_mul,← map_mul,
      ← map_mul,mul_inv_cancel_right,mul_inv_cancel,map_one,commutatorElement_def]
  rw [he]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))) (norm_nonneg _))
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  rw [mul_comm ‖ρ y - 1‖,two_mul,add_mul]

private theorem cubic (ρ : G →* A) (W : Subgroup G) (b t : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hbt : b*t ≤ 1) (hw : ∀ g ∈ W, ‖ρ g - 1‖ ≤ b*t) (x y z : G)
    (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W) :
    ‖ρ ⁅x,⁅y,z⁆⁆ - 1‖ ≤ (4 * b^3 * (1 + ‖(1 : A)‖)^4 * t) * t^2 := by
  let C := 1 + ‖(1 : A)‖
  have hn (g : G) (hg : g ∈ W) : ‖ρ g⁻¹‖ ≤ C :=
    (norm_le_norm_sub_add _ 1).trans (add_le_add_left ((hw _ (W.inv_mem hg)).trans hbt) _)
  have hu : ⁅y,z⁆ ∈ W := W.mul_mem (W.mul_mem (W.mul_mem hy hz) (W.inv_mem hy)) (W.inv_mem hz)
  have hi : ‖ρ ⁅y,z⁆ - 1‖ ≤ (2 * (b*t) * (b*t)) * C * C := by
    refine (bound ρ y z).trans ?_
    gcongr
    · exact hw _ hy
    · exact hw _ hz
    · exact hn _ hy
    · exact hn _ hz
  refine (bound ρ x ⁅y,z⁆).trans ?_
  calc
    _ ≤ (2 * (b*t) * ((2 * (b*t) * (b*t)) * C * C)) * C * C := by
      gcongr
      · exact hw _ hx
      · exact hn _ hx
      · exact hn _ hu
    _ = _ := by unfold C; ring

private theorem fixed {K W : Subgroup G} (η : K →* ℂˣ) (θ : MulAut G)
    (hinv : ∀ k l : K, θ k.val = l.val → η k = η l)
    (hcom : ∀ g ∈ W, ∀ h ∈ W, ⁅g,h⁆ ∈ K)
    (htri : ∀ g ∈ W, ∀ h ∈ W, ∀ k l : K, l.val = ⁅g,⁅h,k.val⁆⁆ → η l = 1)
    {g h : G} (hg : g ∈ W) (hh : h ∈ W) (hθ : θ h ∈ W) (hk : g * θ h * h⁻¹ ∈ K)
    (m l : K) (hm : m.val ∈ W) (hθm : θ m.val = m.val) (hl : l.val = ⁅g,m.val⁆) :
    η l = 1 := by
  let u : K := ⟨_,hcom h hh _ hm⟩
  let v : K := ⟨_,hcom (θ h) hθ _ hm⟩
  let k : K := ⟨_,hk⟩
  let z : K := ⟨_,hcom g hg _ (W.mul_mem (W.mul_mem (W.mul_mem hθ hm) (W.inv_mem hθ))
    (W.inv_mem hm))⟩
  have hz : η z = 1 := htri g hg _ hθ m z rfl
  have hu : η u = η v := hinv _ _ (by
    change θ ⁅h,m.val⁆ = ⁅θ h,m.val⁆
    simp only [commutatorElement_def,map_mul,map_inv,hθm])
  have he : z * v * l = k * u * m * k⁻¹ * m⁻¹ := by
    apply Subtype.ext
    change ⁅g,⁅θ h,m.val⁆⁆ * ⁅θ h,m.val⁆ * l.val =
      (g * θ h * h⁻¹) * ⁅h,m.val⁆ * m.val * (g * θ h * h⁻¹)⁻¹ * m.val⁻¹
    rw [hl]
    simp only [commutatorElement_def]
    group
  have hh' := congrArg η he
  simp only [map_mul,map_inv,hz,one_mul,hu] at hh'
  apply mul_left_cancel (a := η v)
  rw [hh',mul_one,mul_right_comm _ (η m),mul_inv_cancel_right,mul_comm (η k),mul_inv_cancel_right]

end Character

private theorem reduction {E : Type} [NormedAddCommGroup E]
    {G : Type g} [Group G] [TopologicalSpace G] {e : OpenPartialHomeomorph E G}
    {W K : Subgroup G} {U : Set E} {B : AddSubgroup E}
    (hw : (W : Set G) = e '' U) (hk : (K : Set G) = e '' (B : Set E))
    (hs : U ⊆ e.source) (hbu : (B : Set E) ⊆ U)
    (hp : ∀ x ∈ U, ∀ y ∈ U, e.symm (e x * e y) - (x + y) ∈ B) :
    K ≤ W ∧ (∀ g ∈ W, ∀ h ∈ W, ⁅g,h⁆ ∈ K) ∧
    (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x + y - z ∈ B → e x * e y * (e z)⁻¹ ∈ K) := by
  have hw' (g : G) : g ∈ W ↔ g ∈ e '' U := Set.ext_iff.mp hw g
  have hk' (g : G) : g ∈ K ↔ g ∈ e '' (B : Set E) := Set.ext_iff.mp hk g
  have hkw : K ≤ W := fun g hg => (hw' g).mpr (image_mono hbu ((hk' g).mp hg))
  let r := fun g : G => (↑(e.symm g) : E ⧸ B)
  have hval (x : E) (hx : x ∈ U) : r (e x) = ↑x := by simp only [r,e.left_inv (hs hx)]
  have hm (g : G) (hg : g ∈ W) (h : G) (hh : h ∈ W) : r (g*h) = r g + r h := by
    obtain ⟨x,hx,rfl⟩ := (hw' _).mp hg
    obtain ⟨y,hy,rfl⟩ := (hw' _).mp hh
    rw [hval x hx,hval y hy,← QuotientAddGroup.mk_add]
    symm
    apply QuotientAddGroup.eq.mpr
    rw [add_comm, ← sub_eq_add_neg]
    exact hp _ hx _ hy
  have hz (g : G) (hg : g ∈ W) : g ∈ K ↔ r g = 0 := by
    constructor
    · intro hg'
      obtain ⟨x,hx,rfl⟩ := (hk' _).mp hg'
      rw [hval _ (hbu hx),QuotientAddGroup.eq_zero_iff]
      exact hx
    · obtain ⟨x,hx,rfl⟩ := (hw' _).mp hg
      rw [hval _ hx,QuotientAddGroup.eq_zero_iff]
      exact fun h => (hk' _).mpr ⟨_,h,rfl⟩
  have hinv (g : G) (hg : g ∈ W) : r g⁻¹ = -r g := by
    apply eq_neg_of_add_eq_zero_right
    rw [← hm _ hg _ (W.inv_mem hg),mul_inv_cancel]
    exact (hz _ W.one_mem).mp K.one_mem
  refine ⟨hkw,?_,?_⟩
  · intro g hg h hh
    have h1 := W.mul_mem hg hh
    have h2 := W.mul_mem h1 (W.inv_mem hg)
    apply (hz _ (W.mul_mem h2 (W.inv_mem hh))).mpr
    rw [hm _ h2 _ (W.inv_mem hh),hm _ h1 _ (W.inv_mem hg),hm _ hg _ hh,
      hinv _ hg,hinv _ hh]
    abel
  · intro x hx y hy z hz' h
    have he (a : E) (ha : a ∈ U) : e a ∈ W := (hw' _).mpr ⟨_,ha,rfl⟩
    have h1 := W.mul_mem (he _ hx) (he _ hy)
    apply (hz _ (W.mul_mem h1 (W.inv_mem (he _ hz')))).mpr
    rw [hm _ h1 _ (W.inv_mem (he _ hz')),hm _ (he _ hx) _ (he _ hy),hinv _ (he _ hz'),
      hval _ hx,hval _ hy,hval _ hz',← sub_eq_add_neg,← QuotientAddGroup.mk_add,
      ← QuotientAddGroup.mk_sub,QuotientAddGroup.eq_zero_iff]
    exact h

private theorem estimate {F : Type} [NontriviallyNormedField F]
    {E : Type} [NormedAddCommGroup E] [NormedSpace F E]
    {A : Type w} [NormedRing A] {f : E → A} (hf : f =O[𝓝 0] (fun v => v))
    {L : Set E} (hc : IsCompact L) {t : ℕ → Fˣ}
    (ht : Tendsto (fun n => (t n : F)) atTop (𝓝 0)) {c : ℝ} (hc' : 0 < c) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ n in atTop, b * ‖(t n : F)‖ ≤ 1 ∧
      4 * b^3 * (1 + ‖(1 : A)‖)^4 * ‖(t n : F)‖ ≤ c ∧
      ∀ x ∈ t n • L, ‖f x‖ ≤ b * ‖(t n : F)‖ := by
  obtain ⟨a,ha,hf'⟩ := hf.exists_pos
  obtain ⟨R,hR,hL⟩ := hc.isBounded.subset_closedBall_lt 0 0
  let b := a * R
  have hsmall (u : ℝ) {v : ℝ} (hv : 0 < v) : ∀ᶠ n in atTop, u * ‖(t n : F)‖ ≤ v := by
    have h := ht.norm.const_mul u
    exact h.eventually (ge_mem_nhds (by simpa using hv))
  refine ⟨b,(mul_pos ha hR).le,?_⟩
  filter_upwards [hsmall b one_pos,hsmall (4 * b^3 * (1 + ‖(1 : A)‖)^4) hc',
    TwistedLattice.shrink hc ht hf'.bound] with n h1 h2 h3
  refine ⟨h1,h2,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hx' : ‖x‖ ≤ R := by simpa [mem_closedBall] using hL hx
  refine (h3 (show t n • x ∈ t n • L from ⟨x,hx,rfl⟩)).trans ?_
  change a * ‖t n • x‖ ≤ a * R * _
  rw [Units.smul_def,norm_smul,mul_comm ‖(t n : F)‖,← mul_assoc]
  gcongr

private theorem halves {F : Type} [NontriviallyNormedField F] [CharZero F]
    {M T : Type} [NormedAddCommGroup M] [NormedSpace F M]
    [NormedAddCommGroup T] [NormedSpace F T] (L : AddSubgroup (M × T))
    (hl : ∀ p ∈ L, (p.1,0) ∈ L) (t : Fˣ) :
    let u := Units.mk0 (2 : F) two_ne_zero
    let U := t • (scaledSubgroup L u⁻¹ : Set (M × T))
    let D := fun p : M × T => (p.1 + p.1,p.2)
    ∀ p ∈ t • (L : Set (M × T)), ∃ q ∈ U, (-q.1,q.2) ∈ U ∧
      p + (-q.1,q.2) - q ∈ t • (D '' (L : Set (M × T))) := by
  intro u U D
  rintro _ ⟨⟨x,y⟩,hxy,rfl⟩
  let v := u⁻¹ • x
  have h2 : v + v = x := by
    rw [← two_smul F v]
    exact smul_inv_smul u x
  have hx : (x,(0 : T)) ∈ L := hl _ hxy
  have hy : ((0 : M),y) ∈ L := by simpa [Prod.mk_sub_mk] using L.sub_mem hxy hx
  have hv : (v,(0 : T)) ∈ scaledSubgroup L u⁻¹ := by
    change (u⁻¹)⁻¹ • (v,(0 : T)) ∈ L
    rw [inv_inv,Prod.smul_mk,smul_zero]
    exact (show u • v = x from smul_inv_smul u x).symm ▸ hx
  have hv' : (-v,(0 : T)) ∈ scaledSubgroup L u⁻¹ := by
    simpa using (scaledSubgroup L u⁻¹).neg_mem hv
  refine ⟨_,⟨_,hv,rfl⟩,⟨_,hv',?_⟩,⟨_,⟨_,hy,rfl⟩,?_⟩⟩
  · simp [Prod.smul_mk]
  · have h : x + -v - v = 0 := by rw [← h2]; abel
    ext <;> simp [Prod.smul_mk,D,← smul_neg,← smul_add,← smul_sub,h]

end ChartCommutator

open ChartCommutator TwistedLattice in
theorem chartCommutator : ChartCommutatorStatement.{g,w} := by
  intro F _ _ _ _ _ M T _ _ _ _ _ _ _ _ _ _ G _ _ _ _ _ _ _ _ μ _ θ e L t A _ ρ c
    he hθ hc ho hl ht hc' hO D
  let u := Units.mk0 (2 : F) two_ne_zero
  let L₂ := scaledSubgroup L u⁻¹
  have hL₂ : (L₂ : Set (M × T)) = u⁻¹ • (L : Set (M × T)) := by
    ext x
    exact mem_smul_set_iff_inv_smul_mem.symm
  have hcompact : IsCompact (L₂ : Set (M × T)) := hL₂.symm ▸ hc.smul u⁻¹
  have hopen : IsOpen (L₂ : Set (M × T)) := hL₂.symm ▸ ho.smul u⁻¹
  have hproj (p : M × T) (hp : p ∈ L₂) : (p.1,0) ∈ L₂ := by
    change (u⁻¹)⁻¹ • (p.1, (0 : T)) ∈ L
    rw [Prod.smul_mk,smul_zero]
    exact hl _ hp
  have hle : L ≤ L₂ := by
    intro p hp
    change (u⁻¹)⁻¹ • p ∈ L
    rw [inv_inv]
    change (2 : F) • p ∈ L
    rw [two_smul]
    exact L.add_mem hp hp
  let d : (M × T) ≃ₗ[F] (M × T) :=
    (LinearEquiv.smulOfUnit u).prodCongr (LinearEquiv.refl F T)
  have hd : (d : M × T → M × T) = D := by
    funext p
    change ((2 : F) • p.1,p.2) = (p.1 + p.1,p.2)
    rw [two_smul]
  let Z := L.map d.toLinearMap.toAddMonoidHom
  have hz : (Z : Set (M × T)) = D '' (L : Set (M × T)) := by rw [← hd]; rfl
  have hzo : IsOpen (Z : Set (M × T)) := d.toContinuousLinearEquiv.isOpenMap _ ho
  have hzl : Z ≤ L := by
    change (Z : Set (M × T)) ⊆ (L : Set (M × T))
    rw [hz]
    rintro _ ⟨⟨x,y⟩,hxy,rfl⟩
    simpa [D,Prod.mk_add_mk] using L.add_mem hxy (hl _ hxy)
  obtain ⟨b,hb,hb'⟩ := estimate hO hcompact ht hc'
  filter_upwards [twistedLattice μ θ e L₂ t he hθ hcompact hopen hproj ht,
    shrink hcompact ht (e.open_source.mem_nhds he.1),shrink hcompact ht hθ,
    error he L₂ Z hcompact hzo ht,hb'] with n hw hs hθ' hp hn
  obtain ⟨W',_,hw,_⟩ := hw
  let W := W'.toSubgroup
  let U := t n • (L₂ : Set (M × T))
  let B := scaledSubgroup Z (t n)
  have hB : (B : Set (M × T)) = t n • (Z : Set (M × T)) := by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem]
    rfl
  have hbu : (B : Set (M × T)) ⊆ U := by
    rw [hB]
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,hle (hzl hx),rfl⟩
  have hgw (x : M × T) (hx : x ∈ U) : e x ∈ W := (Set.ext_iff.mp hw _).mpr ⟨_,hx,rfl⟩
  have hj : e '' (t n • (L : Set (M × T))) ⊆ (W : Set G) := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact hgw _ ⟨_,hle hx,rfl⟩
  have hnorm (g : G) (hg : g ∈ W) : ‖ρ g - 1‖ ≤ b * ‖(t n : F)‖ := by
    obtain ⟨x,hx,rfl⟩ := (Set.ext_iff.mp hw _).mp hg
    exact hn.2.2 x hx
  intro K η hk hinv hkill J
  rw [← hz,← hB] at hk
  rw [← hB] at hp
  obtain ⟨hkw,hcom,hcancel⟩ := reduction (W := W) hw hk hs hbu (fun x hx y hy => (hp x hx y hy).2)
  have htri (g : G) (hg : g ∈ W) (h : G) (hh : h ∈ W) (k l : K)
      (hl' : l.val = ⁅g,⁅h,k.val⁆⁆) : η l = 1 := by
    apply hkill
    rw [hl']
    exact (cubic ρ W b _ hb (norm_nonneg _) hn.1 hnorm g h _ hg hh (hkw k.property)).trans
      (mul_le_mul_of_nonneg_right hn.2.1 (sq_nonneg _))
  refine ⟨?_,fun g hg h hh => htri g (hj hg) h (hj hh)⟩
  rintro _ ⟨p,hp',rfl⟩ m l hm hml
  obtain ⟨q,hq,hq',hcq⟩ := halves L hl (t n) p hp'
  rw [← hz,← hB] at hcq
  have hθq : θ (e q) = e (-q.1,q.2) := hθ' hq
  refine fixed η θ hinv hcom htri (hj ⟨_,hp',rfl⟩) (hgw _ hq) ?_ ?_ m l (hkw m.property) hm hml
  · rw [hθq]
    exact hgw _ hq'
  · rw [hθq]
    refine hcancel _ ?_ _ hq' _ hq hcq
    obtain ⟨x,hx,rfl⟩ := hp'
    exact ⟨_,hle hx,rfl⟩

end Langlands.Endoscopy.Generic
