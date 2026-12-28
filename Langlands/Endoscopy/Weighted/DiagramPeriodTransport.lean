import Langlands.Endoscopy.Weighted.DiagramSimplePeriods
import Langlands.Endoscopy.Weighted.TorusLogNaturality

/-! # Adjointness of reference period evaluations from absolute roots -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal
open scoped Classical
set_option maxHeartbeats 1600000

variable {Γ N : Type} [Group Γ] [CommGroup N] [MulDistribMulAction Γ N]
  {U V A B R S U' V' A' B' R' S' : Type*}
  [CommGroup U] [CommGroup V] [CommGroup A] [CommGroup B] [CommGroup R] [CommGroup S]
  [CommGroup U'] [CommGroup V'] [CommGroup A'] [CommGroup B'] [CommGroup R'] [CommGroup S']
  {X : TorusComplex Γ U V} {L : TorusComplex Γ A B} {Y : TorusComplex Γ R S} {p : L.Map Y}
  {X' : TorusComplex Γ U' V'} {L' : TorusComplex Γ A' B'} {Y' : TorusComplex Γ R' S'} {p' : L'.Map Y'}
  {E : TorusLogCup X p N} {E' : TorusLogCup X' p' N}
  {I M T I' M' T' : Type} [AddCommGroup M] [AddCommGroup T] [AddCommGroup M'] [AddCommGroup T']
  {Q : RootDatum I M T} {Q' : RootDatum I' M' T'}
  {F K H : Type} [CommGroup F] [CommGroup K] [CommGroup H] {w : F →* K} {χ : w.ker →* H →* N}

/-- Read the two period evaluations in the lattices of an absolute root datum. -/
structure PeriodChart (Q : RootDatum I M T) (E : TorusLogCup X p N) (χ : w.ker →* H →* N) where
  geo : AbsoluteTorus Q X H
  logs : AbsoluteTorus Q.flip L F
  dual : AbsoluteTorus Q.flip Y K
  g : geo.Cover
  l : logs.Cover
  ex : logs.ScalarMap dual p w
  ev : ex.Periods geo E χ

namespace PeriodChart
variable (P : PeriodChart Q E χ) (D : PeriodChart Q' E' χ)
  {g : X.Map X'} {f : Y'.Map Y}

/-- Root transport is covariant on the geometric side and contravariant
on the dual and logarithmic sides. -/
structure Transport (g : X.Map X') (f : Y'.Map Y) where
  log : L'.Map L
  idx : I ≃ I'
  geoCo : ∀ i t, g.f₀ (P.geo.coroot i t) = D.geo.coroot (idx i) t
  geoRoot : ∀ i v, D.geo.root i (g.f₁ v) = P.geo.root (idx.symm i) v
  logCo : ∀ i t, log.f₀ (D.logs.coroot i t) = P.logs.coroot (idx.symm i) t
  logRoot : ∀ i v, P.logs.root i (log.f₁ v) = D.logs.root (idx i) v
  dualCo : ∀ i t, f.f₀ (D.dual.coroot i t) = P.dual.coroot (idx.symm i) t
  dualRoot : ∀ i v, P.dual.root i (f.f₁ v) = D.dual.root (idx i) v

namespace Transport
variable {P D} (a : P.Transport D g f)

theorem exp₀ (x : A') : p.f₀ (a.log.f₀ x) = f.f₀ (p'.f₀ x) := by
  have h : p.f₀.comp a.log.f₀ = f.f₀.comp p'.f₀ := by
    apply D.l.ext
    intro i t
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,a.logCo,P.ex.coroot,D.ex.coroot,a.dualCo]
  exact DFunLike.congr_fun h x

theorem exp₁ (y : B') : p.f₁ (a.log.f₁ y) = f.f₁ (p'.f₁ y) := by
  apply P.dual.root_ext
  intro i
  rw [P.ex.root,a.logRoot,a.dualRoot,D.ex.root]

theorem left (u : p.f₁.ker) (u' : p'.f₁.ker) (hu : u.val = a.log.f₁ u'.val) (v : U) :
    E.left u v = E'.left u' (g.f₀ v) := by
  have h : E.left u = (E'.left u').comp g.f₀ := by
    apply P.g.ext
    intro i t
    have he : P.ex.rootPeriod i u = D.ex.rootPeriod (a.idx i) u' := by
      apply Subtype.ext
      change P.logs.root i u.val = D.logs.root (a.idx i) u'.val
      rw [hu,a.logRoot]
    rw [MonoidHom.comp_apply,a.geoCo,P.ev.left,D.ev.left,he]
  exact DFunLike.congr_fun h v

variable {b : Q'.Base} (d : D.dual.Weights b)
include d in
theorem right (u : p.f₀.ker) (u' : p'.f₀.ker) (hu : u.val = a.log.f₀ u'.val) (v : V) :
    E.right u v = E'.right u' (g.f₁ v) := by
  obtain ⟨t,he⟩ := D.ex.periods D.l d u'
  have he' : u = ∏ i : b.support, P.ex.corootPeriod (a.idx.symm i.val) (t i) := by
    apply Subtype.ext
    rw [hu]
    change a.log.f₀ (p'.f₀.ker.subtype u') = p.f₀.ker.subtype _
    rw [he,map_prod,map_prod,map_prod]
    exact Finset.prod_congr rfl fun i _ => a.logCo i.val (t i).val
  rw [he,he',map_prod,map_prod,MonoidHom.finsetProd_apply,MonoidHom.finsetProd_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (D.ev.right i.val (t i) (g.f₁ v)).symm
  rw [P.ev.right,a.geoRoot]

/-- Adjointness on both full kernels using only absolute generator identities. -/
def adjoint (a : P.Transport D g f) (d : D.dual.Weights b) : TorusLogCup.Adjoint E E' g f where
  log := a.log
  exp₀ := a.exp₀
  exp₁ := a.exp₁
  left := a.left
  right := a.right d

end Transport
end PeriodChart
end Langlands.Endoscopy.Weighted.WeylCup
