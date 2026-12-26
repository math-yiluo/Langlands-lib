import Langlands.Endoscopy.Weighted.WeylDescent
import Langlands.Endoscopy.Weighted.WeylRestriction

/-! # Transport of reflection tests through algebraic changes of coordinates -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal

variable {G M U V U' V' : Type*} [Group G] [CommGroup M] [MulDistribMulAction G M]
  [CommGroup U] [CommGroup V] [CommGroup U'] [CommGroup V']
  {X : TorusComplex G U V} {X' : TorusComplex G U' V'} {s : G} {x : (G → U) × V}

/-- Algebraic change of coordinates, ignoring the regularity predicate. -/
structure Coordinates (X : TorusComplex G U V) (X' : TorusComplex G U' V') where
  f : (restrict (MonoidHom.id G) X).Map (restrict (MonoidHom.id G) X')
  bij₀ : Function.Bijective f.f₀
  bij₁ : Function.Bijective f.f₁

namespace Coordinates
variable (c : Coordinates X X')

theorem act₀ (g : G) (u : U) : c.f.f₀ (X.act₀ g u) = X'.act₀ g (c.f.f₀ u) := c.f.eq₀ g u

theorem act₁ (g : G) (v : V) : c.f.f₁ (X.act₁ g v) = X'.act₁ g (c.f.f₁ v) := c.f.eq₁ g v

theorem diff (u : U) : c.f.f₁ (X.d u) = X'.d (c.f.f₀ u) := c.f.comm u

theorem cycle_of_push (hr : X.regular x.1) (h : X'.IsCycle (c.f.push x)) : X.IsCycle x := by
  refine ⟨hr,fun g k => c.bij₀.1 ?_,fun g => c.bij₁.1 ?_⟩
  · rw [map_mul,c.act₀]
    exact h.2.1 g k
  · rw [c.diff,map_mul,map_inv,c.act₁]
    exact h.2.2 g

theorem push_pow (x : (G → U) × V) (m : ℕ) : c.f.push (x ^ m) = (c.f.push x) ^ m := by
  refine Prod.ext (funext fun g => ?_) ?_
  · exact map_pow c.f.f₀ (x.1 g) m
  · exact map_pow c.f.f₁ x.2 m

theorem push_shift (x : (G → U) × V) (u : U) :
    c.f.push (x * X.boundary u) = c.f.push x * X'.boundary (c.f.f₀ u) := by
  refine Prod.ext (funext fun g => ?_) ?_
  · change c.f.f₀ (x.1 g * (u⁻¹ * X.act₀ g u)) = _
    rw [map_mul,map_mul,map_inv,c.act₀]
    rfl
  · exact (map_mul _ x.2 (X.d u)).trans (congrArg (c.f.f₁ x.2 * ·) (c.diff u))

/-- Pull back two successive boundary shifts to a single one. -/
theorem shifts (x : (G → U) × V) (v w : U') : ∃ u,
    c.f.push (x * X.boundary u) = c.f.push x * X'.boundary v * X'.boundary w := by
  obtain ⟨u,h⟩ := c.bij₀.2 (v * w)
  refine ⟨u,?_⟩
  rw [c.push_shift,h,mul_assoc]
  congr 1
  refine Prod.ext (funext fun g => ?_) (map_mul _ _ _)
  change (v * w)⁻¹ * X'.act₀ g (v * w) = v⁻¹ * X'.act₀ g v * (w⁻¹ * X'.act₀ g w)
  rw [mul_inv_rev,map_mul]
  ac_rfl

def support (P : LogSupport X' s) : LogSupport X s where
  cochain := P.cochain.comap c.f.f₀
  point := P.point.comap c.f.f₁
  stable₀ g hg u hu := by
    change c.f.f₀ (X.act₀ g u) ∈ P.cochain
    rw [c.act₀]
    exact P.stable₀ g hg _ hu
  stable₁ g hg v hv := by
    change c.f.f₁ (X.act₁ g v) ∈ P.point
    rw [c.act₁]
    exact P.stable₁ g hg _ hv
  differential u hu := by
    change c.f.f₁ (X.d u) ∈ P.point
    rw [c.diff]
    exact P.differential _ hu

/-- A point norm in the changed coordinates supplies one in the original. -/
def pointNorm (P : PointNorm X' s (c.f.push x)) : PointNorm X s x where
  v := (c.bij₁.2 P.v).choose
  point := by
    apply c.bij₁.1
    rw [map_mul,c.act₁,(c.bij₁.2 P.v).choose_spec]
    exact P.point
  at_s := c.bij₀.1 (P.at_s.trans (map_one _).symm)

def reflectionNorm (P : ReflectionNorm X' s (c.f.push x)) : ReflectionNorm X s x where
  v := (c.bij₁.2 P.v).choose
  point := by
    apply c.bij₁.1
    rw [map_mul,c.act₁,(c.bij₁.2 P.v).choose_spec]
    exact P.point
  at_s := c.bij₀.1 (P.at_s.trans (map_one _).symm)
  lift g hg := by
    obtain ⟨u,hu,hd⟩ := P.lift g hg
    obtain ⟨w,rfl⟩ := c.bij₀.2 u
    refine ⟨w,c.bij₀.1 ?_,c.bij₁.1 ?_⟩
    · rw [map_mul,c.act₀]
      exact hu
    · rw [c.diff,map_div,c.act₁,(c.bij₁.2 P.v).choose_spec]
      exact hd

end Coordinates

variable {A B R S A' B' R' S' : Type*}
  [CommGroup A] [CommGroup B] [CommGroup R] [CommGroup S]
  [CommGroup A'] [CommGroup B'] [CommGroup R'] [CommGroup S']
  {L : TorusComplex G A B} {Y : TorusComplex G R S} {p : L.Map Y}
  {L' : TorusComplex G A' B'} {Y' : TorusComplex G R' S'} {p' : L'.Map Y'}
  {E : TorusLogCup X p M} {E' : TorusLogCup X' p' M}
  {c : Coordinates X X'} {d : Coordinates Y Y'} {e : Coordinates L L'}
  {z : (G → R) × S}

/-- The logarithm change lies above the dual change. The two period
pairings agree in the geometric coordinates. -/
structure CupChange (E : TorusLogCup X p M) (E' : TorusLogCup X' p' M)
    (c : Coordinates X X') (d : Coordinates Y Y') (e : Coordinates L L') : Prop where
  exp₀ : ∀ a, p'.f₀ (e.f.f₀ a) = d.f.f₀ (p.f₀ a)
  exp₁ : ∀ b, p'.f₁ (e.f.f₁ b) = d.f.f₁ (p.f₁ b)
  left : ∀ (b : p.f₁.ker) (b' : p'.f₁.ker), e.f.f₁ b.val = b'.val →
    ∀ u, E.left b u = E'.left b' (c.f.f₀ u)
  right : ∀ (a : p.f₀.ker) (a' : p'.f₀.ker), e.f.f₀ a.val = a'.val →
    ∀ v, E.right a v = E'.right a' (c.f.f₁ v)

namespace CupChange
variable (D : CupChange E E' c d e)
include D

theorem lift₀ (P : Subgroup A') (u : R) (h : ∃ a ∈ P, p'.f₀ a = d.f.f₀ u) :
    ∃ a ∈ P.comap e.f.f₀, p.f₀ a = u := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨t,rfl⟩ := e.bij₀.2 a
  exact ⟨t,ha,d.bij₀.1 ((D.exp₀ t).symm.trans he)⟩

theorem lift₁ (P : Subgroup B') (v : S) (h : ∃ b ∈ P, p'.f₁ b = d.f.f₁ v) :
    ∃ b ∈ P.comap e.f.f₁, p.f₁ b = v := by
  obtain ⟨b,hb,he⟩ := h
  obtain ⟨t,rfl⟩ := e.bij₁.2 b
  exact ⟨t,hb,d.bij₁.1 ((D.exp₁ t).symm.trans he)⟩

theorem kills₀ (P : LogSupport L' s) (u : U) (h : P.kills₀ E' (c.f.f₀ u)) :
    (e.support P).kills₀ E u := by
  intro b hb
  have hker : p'.f₁ (e.f.f₁ b.val) = 1 := by rw [D.exp₁,MonoidHom.mem_ker.mp b.property,map_one]
  exact (D.left b ⟨_,hker⟩ rfl u).trans (h _ hb)

theorem kills₁ (P : LogSupport L' s) (v : V) (h : P.kills₁ E' (c.f.f₁ v)) :
    (e.support P).kills₁ E v := by
  intro a ha
  have hker : p'.f₀ (e.f.f₀ a.val) = 1 := by rw [D.exp₀,MonoidHom.mem_ker.mp a.property,map_one]
  exact (D.right a ⟨_,hker⟩ rfl v).trans (h _ ha)

/-- Pull the small and large logarithm supports back together. -/
def localSupport (P : LocalSupport E' s (c.f.push x) (d.f.push z)) : LocalSupport E s x z where
  small := e.support P.small
  large := e.support P.large
  nested _ h := P.nested h
  diff₀ a ha := by
    change e.f.f₀ (L.act₀ s a / a) ∈ P.small.cochain
    rw [map_div,e.act₀]
    exact P.diff₀ _ ha
  diff₁ b hb := by
    change e.f.f₁ (L.act₁ s b / b) ∈ P.small.point
    rw [map_div,e.act₁]
    exact P.diff₁ _ hb
  refl := D.lift₀ _ _ P.refl
  central g hg := D.lift₀ _ _ (P.central g hg)
  point := D.lift₁ _ _ P.point
  kill_refl := D.kills₀ _ _ P.kill_refl
  kill_central g hg := D.kills₀ _ _ (P.kill_central g hg)
  kill_point := D.kills₁ _ _ P.kill_point

def periodNorm (k : p.f₀.ker) (k' : p'.f₀.ker) (hk : e.f.f₀ k.val = k'.val)
    (P : PeriodNorm X' s (c.f.push x) (E'.right k')) : PeriodNorm X s x (E.right k) where
  v := (c.bij₁.2 P.v).choose
  point := by
    apply c.bij₁.1
    rw [map_mul,c.act₁,(c.bij₁.2 P.v).choose_spec]
    exact P.point
  at_s := c.bij₀.1 (P.at_s.trans (map_one _).symm)
  lift g hg := by
    obtain ⟨u,hu,hd⟩ := P.lift g hg
    obtain ⟨w,rfl⟩ := c.bij₀.2 u
    refine ⟨w,c.bij₀.1 ?_,?_⟩
    · rw [map_mul,c.act₀]
      exact hu
    · rw [D.right k k' hk,D.right k k' hk,c.diff,map_div,c.act₁,(c.bij₁.2 P.v).choose_spec]
      exact hd

theorem descent (hr : Y.regular (z ^ 3).1)
    (P : DescentTest E' s (c.f.push x) (d.f.push z)) : DescentTest E s x z := by
  cases P with
  | ordinary h =>
    apply DescentTest.ordinary
    cases h with
    | geometric N => exact .geometric (c.reflectionNorm N)
    | dual N => exact .dual (d.reflectionNorm N)
    | points P Q => exact .points (c.pointNorm P) (d.pointNorm Q)
    | support P => exact .support (D.localSupport P)
  | period l hl k hk N =>
    obtain ⟨a,rfl⟩ := e.bij₀.2 l
    have he : e.f.f₀ (a * L.act₀ s a) = k.val := by rw [map_mul,e.act₀,hk]
    have hker : p.f₀ (a * L.act₀ s a) = 1 := by
      apply d.bij₀.1
      rw [← D.exp₀,he,MonoidHom.mem_ker.mp k.property,map_one]
    exact .period a (d.bij₀.1 ((D.exp₀ a).symm.trans hl)) ⟨_,hker⟩ rfl
      (D.periodNorm ⟨_,hker⟩ k he N)
  | cube hc P =>
    rw [← d.push_pow] at hc P
    exact .cube (d.cycle_of_push hr hc) (D.localSupport P)

/-- Reflection tests may use independent boundary shifts before and after
the coordinate changes. Regularity is needed only on the original side. -/
theorem reflection (u : U') (a : R')
    (hx : ∀ v, X.regular (x * X.boundary v).1)
    (hz : ∀ b, Y.regular (z * Y.boundary b).1)
    (hc : ∀ b, Y.regular ((z * Y.boundary b) ^ 3).1)
    (P : ReflectionTest E' s (c.f.push x * X'.boundary u) (d.f.push z * Y'.boundary a)) :
    ReflectionTest E s x z := by
  obtain ⟨v,b,hx',hz',h⟩ := P
  obtain ⟨v₀,hv⟩ := c.shifts x u v
  obtain ⟨b₀,hb⟩ := d.shifts z a b
  rw [← hv] at hx' h
  rw [← hb] at hz' h
  exact ⟨v₀,b₀,c.cycle_of_push (hx _) hx',d.cycle_of_push (hz _) hz',D.descent (hc _) h⟩

end CupChange
end Langlands.Endoscopy.Weighted.WeylCup
