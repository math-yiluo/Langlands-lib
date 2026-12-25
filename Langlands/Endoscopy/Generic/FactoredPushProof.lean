import Langlands.Endoscopy.Generic.FactoredPush
import Langlands.Endoscopy.Generic.PolarizedPushProof

/-! # Compact character comparison using the two factors -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open scoped commutatorElement
open HarmonicAnalysis MeasureTheory Hecke.TestFunction
universe g h r s
namespace FactoredPush

variable {G : Type g} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {μ : Measure G} {C : CompactType μ} {U Q : Subgroup G} {χ : U →* ℂˣ}
  {J : Type h} [Group J] {x : J →* G} {R : Type r} [Group R] {S : Type s} [Group S]
  {p : J →* R × S}

private theorem conjMem (hx : ∀ k : C.K, ∃ g : J, x g = k.val)
    (hk : ∀ g : J, p g = 1 ↔ x g ∈ C.K) (g : J) (k : C.K) :
    x g * k.val * (x g)⁻¹ ∈ C.K := by
  obtain ⟨h,hh⟩ := hx k
  have hh' := (hk h).mpr (hh.symm ▸ k.property)
  rw [← hh,← map_inv,← map_mul,← map_mul,← hk]
  simp [hh']

private theorem intertwines (hx : ∀ k : C.K, ∃ g : J, x g = k.val)
    (hk : ∀ g : J, p g = 1 ↔ x g ∈ C.K)
    (hr : ∀ r, ∃ g : J, p g = (r,1) ∧ x g ∈ U)
    (hs : ∀ s, ∃ g : J, p g = (1,s) ∧ x g ∈ Q)
    (hf : C.Factored U χ Q)
    (hi : ∀ g : J, x g ∈ U → C.Intertwines (x g) → x g ∈ C.K)
    (g : J) (hg : C.Intertwines (x g)) : (p g).1 = 1 := by
  obtain ⟨u,hu,hu'⟩ := hr (p g).1
  obtain ⟨v,hv,hv'⟩ := hs (p g).2
  have hw : x (g * (u*v)⁻¹) ∈ C.K := (hk _).mp (by
    rw [map_mul,map_inv,mul_inv_eq_one,map_mul,hu,hv]
    ext <;> simp)
  let w : C.K := ⟨_,hw⟩
  have he : x g = w.val * (x u * x v) := by
    change _ = x (g * (u*v)⁻¹) * _
    rw [← map_mul,← map_mul,inv_mul_cancel_right]
  have hc (k : C.K) (h : k.val ∈ Q) :
      C.η ⟨_,conjMem hx hk u k⟩ = 1 := by
    have hvk := conjMem hx hk v⁻¹ k
    rw [map_inv,inv_inv] at hvk
    let l : C.K := ⟨_,hvk⟩
    let b : C.K := ⟨_,conjMem hx hk u k⟩
    have hl : C.η l = 1 := hf.2.2
      ⟨_,Q.mul_mem (Q.mul_mem (Q.inv_mem hv') h) hv'⟩ hvk
    have h1 := hg (w * b * w⁻¹) l (by
      change w.val * (x u * k.val * (x u)⁻¹) * w.val⁻¹ * x g =
        x g * ((x v)⁻¹ * k.val * x v)
      rw [he]
      group)
    rw [map_mul,map_mul,map_inv,hl,mul_comm (C.η w),mul_inv_cancel_right] at h1
    exact h1
  have hb (k : C.K) (h : k.val ∈ U) :
      C.η ⟨_,conjMem hx hk u k⟩ = C.η k := by
    let a : U := ⟨_,hu'⟩
    let b : U := ⟨_,h⟩
    have h1 := hf.2.1 (a*b*a⁻¹) (conjMem hx hk u k)
    rw [map_mul,map_mul,map_inv,mul_comm (χ a),mul_inv_cancel_right] at h1
    exact h1.trans (hf.2.1 b k.property).symm
  have huK : x u ∈ C.K := by
    apply hi u hu'
    intro l k hlk
    obtain ⟨y,z,hy,hz,heq⟩ := hf.1 k
    let b : C.K := ⟨_,hy⟩
    let c : C.K := ⟨_,hz⟩
    have h1 : k = b*c := Subtype.ext heq
    have h2 : l = (⟨_,conjMem hx hk u b⟩ : C.K) * ⟨_,conjMem hx hk u c⟩ := by
      apply Subtype.ext
      change l.val = (x u * b.val * (x u)⁻¹) * (x u * c.val * (x u)⁻¹)
      rw [eq_mul_inv_iff_mul_eq.mpr hlk,h1]
      change x u * (b.val * c.val) * (x u)⁻¹ = _
      group
    rw [h1,h2,map_mul,map_mul,hb b y.property,hc c z.property,
      show C.η c = 1 from hf.2.2 z hz]
  have h1 := (hk _).mpr huK
  rw [hu] at h1
  exact congrArg Prod.fst h1

/-- Suppose every element of `C.K` has the form `x g`, and every `x g * (θ (x g))⁻¹`
lies in `C.K`. If `C` factors along `U` and `Q` with a character `χ` on `U` preserved
by `θ`, and `θ` preserves `Q`, then `θ` maps `C.K` into itself and preserves `C.η`. -/
theorem invariant {θ : MulAut G} (hx : ∀ k : C.K, ∃ g : J, x g = k.val)
    (hdef : ∀ g : J, x g * (θ (x g))⁻¹ ∈ C.K) (hf : C.Factored U χ Q)
    (hu : ∀ u : U, ∃ v : U, v.val = θ u ∧ χ v = χ u)
    (hq : ∀ q ∈ Q, θ q ∈ Q) (k : C.K) :
    ∃ l : C.K, l.val = θ k ∧ C.η l = C.η k := by
  have ht (y : G) (hy : y ∈ C.K) : θ y ∈ C.K := by
    obtain ⟨g,hg⟩ := hx ⟨y,hy⟩
    have hh := hdef g
    change x g = y at hg
    rw [hg] at hh
    have hm := C.K.mul_mem (C.K.inv_mem hh) hy
    rw [mul_inv_rev,inv_inv,inv_mul_cancel_right] at hm
    exact hm
  obtain ⟨u,q,hy,hz,he⟩ := hf.1 k
  obtain ⟨v,hv,hχ⟩ := hu u
  have hv' : v.val ∈ C.K := hv.symm ▸ ht _ hy
  let b : C.K := ⟨_,hv'⟩
  let c : C.K := ⟨_,ht _ hz⟩
  refine ⟨b*c,?_,?_⟩
  · change v.val * θ q = _
    rw [he,map_mul,hv]
  · have hk : k = (⟨_,hy⟩ : C.K) * ⟨_,hz⟩ := Subtype.ext he
    rw [map_mul,hk,map_mul,show C.η b = χ v from hf.2.1 v hv',
      show C.η c = 1 from hf.2.2 ⟨_,hq _ q.property⟩ (ht _ hz),
      hf.2.1 u hy,hf.2.2 q hz,hχ]

private theorem phase {θ : MulAut G} (hx : ∀ k : C.K, ∃ g : J, x g = k.val)
    (hk : ∀ g : J, p g = 1 ↔ x g ∈ C.K)
    (hdef : ∀ g : J, x g * (θ (x g))⁻¹ ∈ C.K)
    (hr : ∀ r, ∃ g : J, p g = (r,1) ∧ x g ∈ U)
    (hs : ∀ s, ∃ g : J, p g = (1,s) ∧ x g ∈ Q)
    (hf : C.Factored U χ Q)
    (hu : ∀ u : U, ∃ v : U, v.val = θ u ∧ χ v = χ u)
    (hq : ∀ q ∈ Q, θ q ∈ Q)
    (g : J) (hg : (p g).1 = 1 ∨ (p g).2 = 1) :
    C.η ⟨_,hdef g⟩ = 1 := by
  let b (j : J) : C.K := ⟨_,hdef j⟩
  have same (j : J) (hj : p j = p g) : C.η (b g) = C.η (b j) := by
    have hw : x (g * j⁻¹) ∈ C.K := (hk _).mp (by rw [map_mul,map_inv,hj,mul_inv_cancel])
    let w : C.K := ⟨_,hw⟩
    obtain ⟨l,hl,hη⟩ := invariant hx hdef hf hu hq w
    have he : b g = w * b j * l⁻¹ := by
      apply Subtype.ext
      change x g * (θ (x g))⁻¹ = x (g * j⁻¹) * (x j * (θ (x j))⁻¹) * l.val⁻¹
      rw [hl]
      change _ = _ * (θ (x (g * j⁻¹)))⁻¹
      rw [map_mul,map_inv,map_mul θ,map_inv]
      group
    rw [he,map_mul,map_mul,map_inv,hη,mul_comm (C.η w),mul_inv_cancel_right]
  change C.η (b g) = 1
  rcases hg with h|h
  · obtain ⟨j,hj,hj'⟩ := hs (p g).2
    rw [same j (by rw [hj,← h])]
    exact hf.2.2 ⟨_,Q.mul_mem hj' (Q.inv_mem (hq _ hj'))⟩ (hdef j)
  · obtain ⟨j,hj,hj'⟩ := hr (p g).1
    rw [same j (by rw [hj,← h])]
    let u : U := ⟨_,hj'⟩
    obtain ⟨v,hv,hχ⟩ := hu u
    have he : (u*v⁻¹).val = (b j).val := by
      change u.val * v.val⁻¹ = u.val * (θ u.val)⁻¹
      rw [hv]
    have hm : (u*v⁻¹).val ∈ C.K := he.symm ▸ (b j).property
    have hb : b j = ⟨_,hm⟩ := Subtype.ext he.symm
    rw [hb,hf.2.1 (u*v⁻¹) hm,map_mul,map_inv,hχ,mul_inv_cancel]

end FactoredPush

open FactoredPush in
set_option maxHeartbeats 600000 in
theorem factoredPush : FactoredPushStatement.{g,h,r,s} := by
  intro G _ _ _ _ _ _ H _ _ _ _ _ _ μ _ _ ν _ θ ι V δ τ P J C c a R _ _ S _ _ p U Q χ x
    hpush hfi hθ hθθ ha hι hj hv hpre hvol hx hk hdef hr hs hd hind hf hu hq hi hc hm hcomm d
  have hsurj : Function.Surjective p := by
    rintro ⟨r,s⟩
    obtain ⟨u,h1,_⟩ := hr r
    obtain ⟨v,h2,_⟩ := hs s
    exact ⟨u*v,by rw [map_mul,h1,h2]; ext <;> simp⟩
  refine ⟨?_,polarizedPush μ ν θ ι V δ τ P J C c a p hpush hfi hθ hι hj hv hpre hvol
    hsurj hd hind ?_ ?_ hcomm (intertwines hx hk hr hs hf hi)⟩
  · intro k
    obtain ⟨l,hl,hη⟩ := invariant hx hdef hf hu hq k
    exact ⟨l,by rw [hl,hθθ],hη⟩
  · intro g m
    obtain ⟨k,hk',hη⟩ := hc m
    let b : C.K := ⟨_,conjMem hx hk g k⟩
    have he : (b * k⁻¹).val = ⁅x g, a * ι m * a⁻¹⁆ := by
      rw [← hk']
      rfl
    have hh := hm g m _ he
    rw [map_mul,map_inv,hη,mul_inv_eq_one] at hh
    refine ⟨b,?_,hh⟩
    change (a * g.val * a⁻¹) * k.val * (a * g.val * a⁻¹)⁻¹ = _
    rw [hk']
    group
  · intro g
    refine ⟨⟨_,hdef g⟩,?_,phase hx hk hdef hr hs hf hu hq g⟩
    change a * g.val * a⁻¹ * (θ (a * g.val * a⁻¹))⁻¹ = _
    rw [map_mul,map_inv,ha]
    group

end Langlands.Endoscopy.Generic
