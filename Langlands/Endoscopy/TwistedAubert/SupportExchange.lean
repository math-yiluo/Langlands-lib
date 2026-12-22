import Langlands.Endoscopy.TwistedAubert.FlagQuotients
import Mathlib.LinearAlgebra.LinearPMap

/-! # Exchanging support quotients without choosing an evaluation domain -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert

universe u v
variable {G : Type u} [Group G] {R : Rep.{v} ℂ G} {k : ℕ}
  {F : ObjectRepFiltration R k} {T : Module.End ℂ R} {τ : Equiv.Perm (Fin k)}

/-- On the intersection with the partner's upper step, being in the lower
step is preserved. Every upper section can be corrected by a lower section
so its transform belongs to the partner's upper step. -/
structure SupportExchange (F : ObjectRepFiltration R k)
    (T : Module.End ℂ R) (τ : Equiv.Perm (Fin k)) : Prop where
  twice : Function.Involutive τ
  square : Function.Involutive T
  lower : ∀ i x, x ∈ F.subrepresentation i.succ →
    T x ∈ F.subrepresentation (τ i).castSucc → x ∈ F.subrepresentation i.castSucc
  lift : ∀ i x, x ∈ F.subrepresentation i.succ →
    ∃ y ∈ F.subrepresentation i.castSucc, T (x - y) ∈ F.subrepresentation (τ i).succ

namespace SupportExchange

abbrev upper (F : ObjectRepFiltration R k) (i : Fin k) :=
  (F.subrepresentation i.succ).toSubmodule

abbrev small (F : ObjectRepFiltration R k) (i : Fin k) :=
  (F.subrepresentation i.castSucc).toSubmodule

abbrev extra (F : ObjectRepFiltration R k) (T : Module.End ℂ R) (τ : Equiv.Perm (Fin k))
    (i : Fin k) := (small F (τ i)).comap T

private def topMap (F : ObjectRepFiltration R k) (i : Fin k) :
    R →ₗ.[ℂ] F.gradedRepresentation i :=
  ⟨upper F i, (F.gradedProjection i).hom.toLinearMap⟩

private def bottomMap (F : ObjectRepFiltration R k) (T : Module.End ℂ R)
    (τ : Equiv.Perm (Fin k)) (i : Fin k) : R →ₗ.[ℂ] F.gradedRepresentation i :=
  ⟨extra F T τ i, 0⟩

variable (h : SupportExchange F T τ)

include h in
private theorem overlap (i : Fin k) (x : (topMap F i).domain)
    (y : (bottomMap F T τ i).domain) (e : (x : R) = y) :
    topMap F i x = bottomMap F T τ i y := by
  apply (F.gradedProjection_eq_zero_iff i x).mpr
  apply h.lower i x x.property
  rw [e]
  exact y.property

private def evaluate (h : SupportExchange F T τ) (i : Fin k) :
    (upper F i ⊔ extra F T τ i : Submodule ℂ R) →ₗ[ℂ] F.gradedRepresentation i :=
  ((topMap F i).sup (bottomMap F T τ i) (h.overlap i)).toFun

include h in
private theorem evaluate_sum (i : Fin k) (x : upper F i) (y : extra F T τ i)
    (z : (upper F i ⊔ extra F T τ i : Submodule ℂ R)) (e : (x : R) + y = z) :
    h.evaluate i z = (F.gradedProjection i).hom x := by
  have he := LinearPMap.sup_apply (h.overlap i) x y z e
  change h.evaluate i z = (F.gradedProjection i).hom x + 0 at he
  exact he.trans (add_zero _)

private theorem small_le_upper (F : ObjectRepFiltration R k) (i : Fin k) :
    small F i ≤ upper F i :=
  F.monotone_subrepresentation (Fin.castSucc_le_succ i)

include h in
private theorem regular (i : Fin k) (x : (upper F i ⊔ extra F T τ i : Submodule ℂ R)) :
    T x ∈ (upper F (τ i) ⊔ extra F T τ (τ i) : Submodule ℂ R) := by
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp x.property
  obtain ⟨c,hc,hac⟩ := h.lift i a ha
  rw [← e,map_add]
  refine Submodule.mem_sup.mpr ⟨T (a-c) + T b, (upper F (τ i)).add_mem hac
    (small_le_upper F (τ i) hb), T c, ?_, ?_⟩
  · change T (T c) ∈ small F (τ (τ i))
    rw [h.square,h.twice]
    exact hc
  · rw [map_sub]
    abel

include h in
private theorem zero (i : Fin k) (x : (upper F i ⊔ extra F T τ i : Submodule ℂ R))
    (hx : h.evaluate i x = 0) :
    h.evaluate (τ i) ⟨T x,h.regular i x⟩ = 0 := by
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp x.property
  have hlo := (F.gradedProjection_eq_zero_iff i ⟨a,ha⟩).mp
    ((h.evaluate_sum i ⟨a,ha⟩ ⟨b,hb⟩ x e).symm.trans hx)
  have hex : T a ∈ extra F T τ (τ i) := by
    change T (T a) ∈ small F (τ (τ i))
    rw [h.square,h.twice]
    exact hlo
  refine (h.evaluate_sum (τ i) ⟨T b,small_le_upper F _ hb⟩ ⟨T a,hex⟩ _ ?_).trans
    ((F.gradedProjection_eq_zero_iff _ _).mpr hb)
  change T b + T a = T x
  rw [add_comm,← map_add,e]

/-- The original upper step plus the inverse image of the partner's lower
step suffices as a domain of evaluation. -/
def domains (h : SupportExchange F T τ) : QuotientDomains F T where
  domain i := upper F i ⊔ extra F T τ i
  upper _ := le_sup_left
  ev := h.evaluate
  agrees i x := h.evaluate_sum i x 0 _ (add_zero _)
  partner := τ
  twice := h.twice
  square := h.square
  regular := h.regular
  zero := h.zero

end SupportExchange

namespace QuotientDomains
open SupportExchange
variable (D : QuotientDomains F T)

private theorem flag_step (i : Fin (k+1)) :
    D.flag.F i.val = (F.subrepresentation i).toSubmodule := by
  change (F.subrepresentation ⟨min i.val k,by omega⟩).toSubmodule = _
  rw [show (⟨min i.val k,by omega⟩ : Fin (k+1)) = i from Fin.ext (min_eq_left (by omega))]

/-- A simultaneous representative on the two original support steps. -/
theorem simultaneous (i : Fin k) (w : F.gradedRepresentation i) :
    ∃ x : SupportExchange.upper F i, T x ∈ SupportExchange.upper F (D.partner i) ∧
      (F.gradedProjection i).hom x = w := by
  obtain ⟨x,hx,hy,hw⟩ := D.flag.lift i w
  change x ∈ D.flag.F i.succ.val at hx
  change T x ∈ D.flag.F (D.partner i).succ.val at hy
  rw [D.flag_step] at hx hy
  exact ⟨⟨x,hx⟩,hy,(D.projection_step i x hx).symm.trans hw⟩

theorem move_step (i : Fin k) (x : SupportExchange.upper F i)
    (ht : T x ∈ SupportExchange.upper F (D.partner i)) :
    D.move i ((F.gradedProjection i).hom x) =
      (F.gradedProjection (D.partner i)).hom ⟨T x,ht⟩ := by
  rw [← D.agrees i x, ← D.agrees (D.partner i) ⟨T x,ht⟩]
  exact D.descend_apply i ⟨x,D.upper _ x.property⟩

/-- Enlarged evaluation domains always imply the two support conditions. -/
theorem exchange : SupportExchange F T D.partner where
  twice := D.twice
  square := D.square
  lower i x hx ht := by
    have htx := small_le_upper F (D.partner i) ht
    apply (F.gradedProjection_eq_zero_iff i ⟨x,hx⟩).mp
    apply (D.move i).injective
    rw [D.move_step i ⟨x,hx⟩ htx,map_zero]
    exact (F.gradedProjection_eq_zero_iff _ _).mpr ht
  lift i x hx := by
    obtain ⟨y,hy,he⟩ := D.simultaneous i ((F.gradedProjection i).hom ⟨x,hx⟩)
    refine ⟨x-y,?_,by rw [sub_sub_cancel]; exact hy⟩
    apply (F.gradedProjection_eq_zero_iff i (⟨x,hx⟩ - y)).mp
    rw [map_sub,he,sub_self]

/-- The quotient map of the twist is independent of the enlarged domains. -/
theorem move_unique (D' : QuotientDomains F T) (i : Fin k) (e : D'.partner i = D.partner i) :
    D'.flag.moveTo i (D.partner i) e = D.move i := by
  ext w
  obtain ⟨x,ht,rfl⟩ := D.simultaneous i w
  rw [D.move_step i x ht, ← D'.agrees i x, ← D'.agrees (D.partner i) ⟨T x,ht⟩]
  exact D'.moveTo_apply i _ e ⟨x,D'.upper i x.property⟩ (D'.upper _ ht)

end QuotientDomains
end Langlands.Endoscopy.TwistedAubert
