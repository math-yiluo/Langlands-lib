import Langlands.Endoscopy.Weighted.RestrictedOrbitEmbedding
import Langlands.Endoscopy.Weighted.LeviFullReduction

/-! # Matching the relative scalar on smaller covering groups -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.LieSplitting.Restriction.Pullback
open Principal TwistedConjugacy LocalDuality StableOrbit Langlands.GroupTheory
open LocalGalois LocalGalois.Separable CharZeroLocalField CoveringLevi
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
variable {S X A S₀ X₀ : Type}
  [Group S] [MulDistribMulAction Gal(SeparableClosure F/F) S] [MulAction Gal(SeparableClosure F/F) X] [MulAction S X] [SMulDistribClass Gal(SeparableClosure F/F) S X]
  {x : MulAction.fixedPoints Gal(SeparableClosure F/F) X} [CommGroup A] [MulDistribMulAction Gal(SeparableClosure F/F) A]
  [Group S₀] [MulDistribMulAction Gal(SeparableClosure F/F) S₀] [MulAction Gal(SeparableClosure F/F) X₀] [MulAction S₀ X₀]
  [SMulDistribClass Gal(SeparableClosure F/F) S₀ X₀] {x₀ : MulAction.fixedPoints Gal(SeparableClosure F/F) X₀} {p : LieSplitting S x A}
  {U U₁ V J J₁ H Y : Type} [CommGroup U] [CommGroup U₁] [CommGroup V]
  [Group J] [Group J₁] [Group H] [MulDistribMulAction Gal(SeparableClosure F/F) J] [MulDistribMulAction Gal(SeparableClosure F/F) J₁]
  [MulAction Gal(SeparableClosure F/F) Y] {B : TwistedSpace H Y} {π : J →* H} {π₁ : J₁ →* H}
  {C : TorusComplex Gal(SeparableClosure F/F) U V} {C₁ : TorusComplex Gal(SeparableClosure F/F) U₁ V} {f : C.Map C₁} {t : PinnedTorus C B π}
  {χ : LocallyConstantH1 Gal(SeparableClosure F/F) A →* ℂˣ} {z : ℂˣ}
  {D : Restriction p S₀ x₀} {R : t.CoverExtension f π₁} {i : OrbitEmbedding (p.orbit χ z) R.pinning}
  (P : Pullback D R i) (ct : R.pinning.Conjugation) (hl : IsLocallyConstant t.v)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
include ct hl P in
theorem conjugation (hr : ∀ z, C.regular z → IsLocallyConstant z) : t.Conjugation where
  torus u := by
    obtain ⟨v,h⟩ := ct.torus (f.f₀ u)
    exact ⟨v,(R.projection _).symm.trans ((congrArg π₁ (R.torus u).symm).trans h)⟩
  equivariant σ g x := by
    simpa only [← R.equiv,R.projection] using ct.equivariant σ (R.φ g) x
  regular z hz := P.lc _ (hl.mul (hr _ hz).inv)

variable {W U' V' V₁' L M M₁ : Type} [Group W] [TopologicalSpace W] [CommGroup U']
  [CommGroup V'] [CommGroup V₁'] [Group L] [Group M] [Group M₁]
  [MulDistribMulAction W L] [MulDistribMulAction W M] [MulDistribMulAction W M₁]
  {B₀ : TorusComplex W U' V'} {B₁ : TorusComplex W U' V₁'} {e : B₁.Map B₀}
  {ρ : L →* M} {ρ₁ : L →* M₁} {Z : WeilTorus B₁ ρ₁} (T : Z.CoverProjection e ρ)
  (Q : C.Pairing B₀) (Q₁ : C₁.Pairing B₁) (hn : TorusComplex.Natural f e Q Q₁)
  (m : CoveringLevi.MatchedRoots F)

/-- Keep the matched roots, Lie root product and semisimple point. The
smaller character is the restriction of the pairing to the kernel. -/
def reduced (hr : ∀ z, C.regular z → IsLocallyConstant z) (hc : R.pinning.Conjugation)
    (hv : IsLocallyConstant t.v) : CoveringLevi.MatchedPinning m where
  W := W
  U := U
  V := V
  U' := U'
  V' := V'
  J := J
  J' := H
  Y' := Y
  L := L
  M := M
  C := C
  D := B₀
  B := B
  π := π
  ρ := ρ
  Q := Q
  t := t
  Z := T.weil
  S := S₀
  Y := X₀
  A := D.Coordinates
  x := x₀
  p := D.splitting
  χ := P.kernel.character Q T.weil.cycle
  i := { incl := P.k, equivariant := P.equiv, j := P.kernel, restrict := P.restrict }
  ct := P.conjugation hc hv hr
  regular := P.lc _ (t.relative_lc P.kernel D.splitting.inverse D.splitting.inverse_lc hv)

variable (hr : ∀ z, C.regular z → IsLocallyConstant z)
  (hr₁ : C₁.regular (R.pinning.relative i.j p.inverse).1)
include hn hr₁ in
theorem relative : m.q.relativeConstant Q₁ R.pinning Z p m.m.ε i.j =
    (P.reduced T Q m hr ct hl).relative :=
  ((P.relativeMap (P.kernel.character Q T.weil.cycle) 1).relativeConstant T.coverMap hn
    (P.reduced T Q m hr ct hl).regular hr₁ m.q m.m.ε).symm

include hn hr₁ in
theorem of_frobenius (h : (P.reduced T Q m hr ct hl).FrobeniusTest) :
    m.q.relativeConstant Q₁ R.pinning Z p m.m.ε i.j = 1 :=
  (P.relative ct hl T Q Q₁ hn m hr hr₁).trans ((P.reduced T Q m hr ct hl).relative_one h)

include hn hr₁ in
theorem normalized (ref : CoveringLevi.MatchedPinning.Reference F)
    (A : (P.reduced T Q m hr ct hl).Realization) (h : A.model.bundle = ref.realization.model.bundle) :
    m.q.relativeConstant Q₁ R.pinning Z p m.m.ε i.j = 1 :=
  (P.relative ct hl T Q Q₁ hn m hr hr₁).trans (ref.normalized A h)

end Langlands.Endoscopy.Weighted.LieSplitting.Restriction.Pullback
