import Langlands.Ngo.PinnedTwist
import Langlands.Ngo.ToralTwistTorsor
import Langlands.Ngo.ToralTwistInvariants
import Langlands.LinearAlgebra.RootDatumFaceTransport

/-! # Simultaneous realization of the Kostant section and the Weyl cover -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Ngo

/-- The height bound is unchanged by transport of a based root datum. -/
theorem coxeterBound_map {I X Y J X' Y' : Type*}
    [Finite I] [Finite J] [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup X'] [AddCommGroup Y'] {P : RootDatum I X Y} {Q : RootDatum J X' Y'}
    (e : RootPairing.Equiv P Q) (b : P.Base) : coxeterBound (b.map e) = coxeterBound b := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  unfold coxeterBound
  rw [← Finset.map_univ_equiv e.indexEquiv, Finset.sup_map]
  simp only [Function.comp_def, Equiv.coe_toEmbedding,
    Langlands.LinearAlgebra.RootDatumFaceTransport.height_map]

theorem goodCharacteristic_split_iff (k : Type u) [Field k] (D : BasedDatum.{u,u,u}) :
    GoodCharacteristic k (splitPinning D k).base ↔ GoodCharacteristic k D.base := by
  unfold GoodCharacteristic
  rw [← coxeterBound_map (splitDatumEquiv D k) (splitPinning D k).base, splitDatumEquiv_base]

/-- Joint data over the same quotient, for fixed split maps and fixed realizations
of the two twists. -/
structure PinnedKostant {k : Type u} [Field k] (D : BasedDatum.{u,u,u})
    (χ : vectorScheme (splitGroup D k) ⟶ toralBase k (splitPinning D k).rootDatum)
    (ε : toralBase k (splitPinning D k).rootDatum ⟶ vectorScheme (splitGroup D k))
    {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
    {ρ : EtaleRightTorsor S (basedAutomorphisms D.datum D.base)}
    (A : ToralTwist f ρ (basedAutomorphisms D.datum D.base).subtype)
    (B : PinnedForm D f ρ) where
  quasiSplit : IsRelativeQuasiSplit B.bundle
  split : RelativeVector (splitGroup D k)
  pulled : RelativeVector ((GroupScheme.baseChange f).obj (splitGroup D k))
  lie : RelativeVector B.bundle
  pair : ToralTwist.KostantPair (splitPinning D k) (splitDatumEquiv D k) A
    (τ := splitOuterAction D k) B split pulled lie χ ε
  finite : IsFinite A.cover.left
  flat : Flat A.cover.left
  surjective : Surjective A.cover.left
  etale : Etale (A.cover.left ∣_ A.regular)
  weyl : A.Weyl
  transitive : weyl.SimplyTransitive
  quotient : ∀ {T : Scheme.{u}} (g : T ⟶ S), Function.Bijective (weyl.quotientMap g)

/-- Ngô §1.3.3, with the field maps chosen before the base and the torsor. -/
def PinnedKostantStatement : Prop :=
  ∀ (k : Type u) [Field k] (D : BasedDatum.{u,u,u}), GoodCharacteristic k D.base →
    ∃ (χ : vectorScheme (splitGroup D k) ⟶ toralBase k (splitPinning D k).rootDatum)
      (ε : toralBase k (splitPinning D k).rootDatum ⟶ vectorScheme (splitGroup D k)),
      IsCharacteristicMap (splitPinning D k) χ ∧ IsKostantSection (splitPinning D k) χ ε ∧
      ∀ {S : Scheme.{u}} (f : S ⟶ Spec (CommRingCat.of k))
        (ρ : EtaleRightTorsor S (basedAutomorphisms D.datum D.base)),
        Nonempty (ToralTwist f ρ (basedAutomorphisms D.datum D.base).subtype) ∧
        Nonempty (PinnedForm D f ρ) ∧
        ∀ (A : ToralTwist f ρ (basedAutomorphisms D.datum D.base).subtype) (B : PinnedForm D f ρ),
          Nonempty (PinnedKostant D χ ε A B)

end Langlands.Ngo
