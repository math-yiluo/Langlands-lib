import Langlands.Endoscopy.Rigid.Global.PlaceInflation
import Langlands.Endoscopy.Rigid.QuotientTorusPairing
import Langlands.Stabilization.Elliptic.LocalTorusTransport

/-! # Rigid pairings over a classical relative torus -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois
open TwistedConjugacy StableOrbit Multiplicative LocalDuality TransferFactor.Global
open Stabilization.Elliptic
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {F : Type} [Field F] [NumberField F] {W : LocalExtensions F} {v : Place F}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : Embeddings F}
  {κ : fixedDual (geometricAction F T)}

local notation "L" => Completion v
local notation "M" => AlgebraicClosure (Completion v)
local notation "U" => _root_.CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F L)) T

/-- The comparison of geometric cocharacters in a classical local value determines
its local character, since the torus splits over the global algebraic closure. -/
theorem placeDual_unique (hT : IsTorus T.toGrp) {χ χ' : PlaceDual T v}
    (h : IsDualImage T v (i v) κ χ) (h' : IsDualImage T v (i v) κ χ') : χ = χ' := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro y
  obtain ⟨x, hx⟩ := (LocalTorusComparison.chart F (TransferFactor.Global.Completion F v) T
    (i v) hT).surjective y.toAdd
  rw [← ofAdd_toAdd y, ← hx]
  exact (h x).trans (h' x).symm

/-- The class and plus character which enter a local rigid torus pairing. -/
structure PairingInput (W : LocalExtensions F) (v : Place F) where
  X : TorusObject (Completion v)
  valid : X.IsValid (AlgebraicClosure (Completion v))
  c : Rigid.SchemeRigidH1 (W v) X.z
  s : TorusDualPlus (K := AlgebraicClosure (Completion v)) X

/-- The value before inversion in the rigid transfer factor. -/
def PairingInput.value (a : PairingInput W v) (hW : W.IsCanonical) : ℂˣ :=
  torusPairing (localTorusFamily hW v) a.X a.valid a.c a.s

/-- The target of the two comparison maps, with torus fixed to the completion of `T`. -/
structure RelativeTarget (T : CommGroupScheme (Spec (CommRingCat.of F))) (v : Place F) where
  Z : GroupScheme (Spec (CommRingCat.of (Completion v)))
  Sbar : CommGroupScheme (Spec (CommRingCat.of (Completion v)))
  z : Z ⟶ ((CommGroupScheme.baseChange (algebraBaseMap F (Completion v))).obj T).toGrp
  q : (CommGroupScheme.baseChange (algebraBaseMap F (Completion v))).obj T ⟶ Sbar

abbrev RelativeTarget.obj (R : RelativeTarget T v) : TorusObject L :=
  ⟨R.Z, U, R.Sbar, R.z, R.q⟩

/-- A morphism of torus pairs along which the plus character pulls back correctly. -/
structure PairingMap (a : PairingInput W v) (Y : TorusObject L) (s : TorusDualPlus (K := M) Y) where
  f : a.X.S ⟶ Y.S
  fbar : a.X.Sbar ⟶ Y.Sbar
  g : a.X.Z ⟶ Y.Z
  hz : a.X.z ≫ CommGroupScheme.groupHom f = g ≫ Y.z
  hq : a.X.q ≫ fbar = f ≫ Y.q
  pull : ∀ y : Ylat L M a.X.Sbar, a.s (ofAdd (YbarPlus.mk a.X.q y)) =
    s (ofAdd (YbarPlus.mk Y.q (latticeMap fbar y)))

def PairingMap.image {a : PairingInput W v} {Y : TorusObject L} {s : TorusDualPlus (K := M) Y}
    (p : PairingMap a Y s) : Rigid.SchemeRigidH1 (W v) Y.z :=
  Rigid.schemeMap (W v) a.X.z Y.z (CommGroupScheme.groupHom p.f) p.g p.hz a.c

/-- Comparison on a common torus pair over the relative torus. The second
class divided by the first comes from the ordinary class `x`. -/
structure RelativePairing (a b : PairingInput W v) (i : Embeddings F)
    (κ : fixedDual (geometricAction F T)) (x : PlaceH1 T v) where
  R : RelativeTarget T v
  valid : R.obj.IsValid M
  s : TorusDualPlus (K := M) R.obj
  left : PairingMap a R.obj s
  right : PairingMap b R.obj s
  relative : right.image = left.image * schemeInflation (W v) R.z (placeClass v T x)
  χ : PlaceDual T v
  dual : IsDualImage T v (i v) κ χ
  restrict : ∀ y : Ylat L M U, (placeCharacter v T χ).val (ofAdd y) =
    s (ofAdd (YbarPlus.mk R.q (latticeMap R.q y)))

variable {a b : PairingInput W v} {x : PlaceH1 T v}

/-- Check the class comparison on representatives, allowing a coboundary
in the completed relative torus. -/
theorem PairingMap.image_eq_of_cocycles {R : RelativeTarget T v}
    {s : TorusDualPlus (K := M) R.obj} (p : PairingMap a R.obj s) (q : PairingMap b R.obj s)
    (C₁ : Rigid.RigidCocycle (W v) (Lie.AffinePoints a.X.S.toGrp M) (pointSubgroup M a.X.z))
    (C₂ : Rigid.RigidCocycle (W v) (Lie.AffinePoints b.X.S.toGrp M) (pointSubgroup M b.X.z))
    (ha : a.c = Rigid.RigidH1.mk (W v) C₁) (hb : b.c = Rigid.RigidH1.mk (W v) C₂)
    (e : Cocycle (M ≃ₐ[L] M) (Lie.AffinePoints R.obj.S.toGrp M))
    (he : IsLocallyConstant e.val) (hx : placeClass v T x = lcClass e he)
    (t : Lie.AffinePoints R.obj.S.toGrp M)
    (h : ∀ w : (W v).carrier,
      affinePointsTarget b.X.S.toGrp (CommGroupScheme.groupHom q.f) (CommAlgCat.of L M)
          (C₂.val.val w) =
        t⁻¹ * (affinePointsTarget a.X.S.toGrp (CommGroupScheme.groupHom p.f) (CommAlgCat.of L M)
          (C₁.val.val w) * e.val ((W v).proj w)) * (W v).proj w • t) :
    q.image = p.image * schemeInflation (W v) R.z (placeClass v T x) := by
  rw [image, image, ha, hb, hx]
  exact schemeMap_mk_eq_mul_schemeInflation (X₁ := a.X) (X₂ := b.X) (X' := R.obj)
    p.f p.g p.hz q.f q.g q.hz C₁ C₂ e he t h

/-- The Tate value of LS (6.3.1) is the quotient of the rigid values. -/
theorem RelativePairing.value_eq (p : RelativePairing a b i κ x) (hW : W.IsCanonical)
    (hT : IsTorus T.toGrp) {d : ℂˣ} (hd : PairsAt T i κ v x d) :
    b.value hW = a.value hW * d := by
  obtain ⟨χ, hχ, hv⟩ := hd
  have hχ' : χ = p.χ := placeDual_unique (i := i) hT hχ p.dual
  subst χ
  have h := torusPairing_eq_mul_of_schemeMap_eq (localTorusFamily_spec hW v)
    a.valid b.valid p.valid p.left.f p.left.fbar p.left.g p.left.hz p.left.hq
    p.right.f p.right.fbar p.right.g p.right.hz p.right.hq a.s b.s p.s p.left.pull p.right.pull
    a.c b.c (schemeInflation (W v) p.R.z (placeClass v T x)) p.relative
  rw [placePairing_schemeInflation hW v p.R.obj p.valid (placeClass v T x) p.s
    (placeCharacter v T p.χ) p.restrict ((hasOrdinaryValue_iff v T p.χ x d).mpr hv)] at h
  exact h

end Langlands.Endoscopy.Rigid.Global
