import Langlands.Endoscopy.Weighted.DiagramComplexTransport
import Langlands.Endoscopy.Weighted.ReferencePairTransport

/-! # Period coordinates for comparison on the reference group -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal groupCohomology
open scoped Classical
set_option maxHeartbeats 1600000

variable {Γ Δ N : Type} [Group Γ] [Group Δ] [CommGroup N]
  [MulDistribMulAction Γ N] [MulDistribMulAction Δ N]
  {U V A B R S : Type*}
  [CommGroup U] [CommGroup V] [CommGroup A] [CommGroup B] [CommGroup R] [CommGroup S]
  {X : TorusComplex Γ U V} {L : TorusComplex Γ A B} {Y : TorusComplex Γ R S} {p : L.Map Y}
  {E : TorusLogCup X p N}
  {I M T I' M' T' : Type} [AddCommGroup M] [AddCommGroup T] [AddCommGroup M'] [AddCommGroup T']
  {Q : RootDatum I M T} {Q' : RootDatum I' M' T'}
  {F K H : Type} [CommGroup F] [CommGroup K] [CommGroup H] {w : F →* K} {χ : w.ker →* H →* N}
  (j : Δ →* Γ) (hj : ∀ g (a : N), j g • a = g • a)

namespace AbsoluteTorus

def restrictTo (D : AbsoluteTorus Q X H) : AbsoluteTorus Q (restrict j X) H where
  co := D.co
  ad := D.ad
  τ := D.τ
  diff := D.diff

def Cover.restrictTo {D : AbsoluteTorus Q X H} (d : D.Cover) : (D.restrictTo j).Cover where
  π := d.π
  cartan := d.cartan
  generate := d.generate

def Weights.restrictTo {D : AbsoluteTorus Q X H} {b : Q.flip.Base} (d : D.Weights b) :
    (D.restrictTo j).Weights b where
  weight := d.weight
  pair := d.pair

end AbsoluteTorus

/-- Pull back the action and keep both period evaluations. -/
def PeriodChart.restrictTo (P : PeriodChart Q E χ) : PeriodChart Q (evaluation E j hj) χ where
  geo := P.geo.restrictTo j
  logs := P.logs.restrictTo j
  dual := P.dual.restrictTo j
  g := P.g.restrictTo j
  l := P.l.restrictTo j
  ex := ⟨P.ex.coroot,P.ex.root⟩
  ev := ⟨P.ev.left,P.ev.right⟩

namespace WordPair
variable {ι : H2 (Rep.ofMulDistribMulAction Γ N) →+ Additive ℂˣ}
  {κ : H2 (Rep.ofMulDistribMulAction Δ N) →+ Additive ℂˣ}
  {P : WordPair Γ N ι} {D : WordPair Δ N κ}

/-- Compare the original pairs using a common scalar period evaluation and
transport of the two normalizer presentations in opposite directions. -/
structure RootComparison (C : PeriodChart Q P.E χ) (C' : PeriodChart Q' D.E χ) where
  map : Δ →* Γ
  coeff : ∀ g (a : N), map g • a = g • a
  invariant : Preserves map ι κ
  alignment : (C.restrictTo map coeff).Alignment C'
  geom : (P.geom.restrictTo map).Transport D.geom alignment.forward
  dual : D.dual.Transport (P.dual.restrictTo map) alignment.backward

namespace RootComparison
variable {C : PeriodChart Q P.E χ} {C' : PeriodChart Q' D.E χ} (r : RootComparison C C')

def comparison : P.Comparison D where
  map := r.map
  coeff := r.coeff
  invariant := r.invariant
  move := {
    g := r.alignment.forward
    f := r.alignment.backward
    adj := r.alignment.adjoint
    geom := r.geom
    dual := r.dual }

include r in
theorem scalar_eq : P.scalar = D.scalar := r.comparison.scalar_eq

end RootComparison
end WordPair
end Langlands.Endoscopy.Weighted.WeylCup
