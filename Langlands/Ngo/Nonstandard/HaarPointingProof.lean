import Langlands.Ngo.Nonstandard.HaarPointing
import Langlands.Ngo.PointedOrbitProof
import Langlands.Ngo.Nonstandard.WeylComparisonProof
import Langlands.Ngo.Nonstandard.WeylMonodromyProof
import Langlands.Ngo.Nonstandard.WeylTwistIsoProof
import Langlands.Ngo.Nonstandard.PairedWeylActionProof
import Langlands.Ngo.Nonstandard.PairedHaarCoordinatesProof

/-! # Invariance of the Haar comparison under changes of frame and lift -/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard

universe u v i j y z

private theorem coordinateChange {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (l : X ≃ₗ[ℤ] Y) (x : X ≃ₗ[ℤ] X) :
    (l.trans (x.trans l).symm).toLinearMap = x⁻¹.toLinearMap := by
  apply LinearMap.ext
  intro v
  exact congrArg x.symm (l.symm_apply_apply v)

/-- Simultaneous translation of matching pointings gives compatible changes of
character coordinates and preserves the relation on pairs of measures. -/
theorem haarPointing {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}} (ψ : Isogeny A B)
    {k : Type u} [Field k] {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
    {D : Type v} [Group D] {ρ : EtaleRightTorsor S D} {a : D →* A.datum.Aut} {b : D →* B.datum.Aut}
    {M : ToralTwist f ρ a} {N : ToralTwist f ρ b} (W : M.Weyl) (V : N.Weyl)
    (g : M.space.bundle ≅ N.space.bundle) (h : M.base.bundle ≅ N.base.bundle)
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r : Spec (CommRingCat.of F) ⟶ S) (c : Over.mk r ⟶ M.base.bundle)
    (t t' : M.Pointing (geometricTest r (SeparableClosure F)))
    {T U : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left] [IsAffine U.X.left]
    (l l' : A.X ≃ₗ[ℤ] geometricCharacters T) (m m' : B.X ≃ₗ[ℤ] geometricCharacters U) :
    HaarPointingStatement ψ W V g h r c t t' l l' m m' := by
  intro hk h₂ hab hgh hc ht ht' hl hm
  have hreg : (geometricProjection r (SeparableClosure F) ≫ c).left ⁻¹ᵁ M.regular = ⊤ := by
    rw [Over.comp_left, Scheme.Hom.comp_preimage, hc, Scheme.Hom.preimage_top]
  have horbit := (pointedOrbit A.base W (algebraBaseMap F (SeparableClosure F) ≫ r)
    (geometricProjection r (SeparableClosure F) ≫ c) hk hreg).2.2
  have : Nonempty (geometricTest r (SeparableClosure F)).left :=
    inferInstanceAs (Nonempty (PrimeSpectrum (SeparableClosure F)))
  have : Subsingleton (geometricTest r (SeparableClosure F)).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum (SeparableClosure F)))
  obtain ⟨q, hq, _⟩ := W.existsUnique_translate t t' (horbit t.frame t.lift t'.lift ht ht')
  obtain ⟨e, he, _⟩ := weylComparison ψ
  obtain ⟨hd, E, hE, _⟩ := weylMonodromy ψ a b e hab he
  obtain ⟨p, hp, _⟩ := weylTwistIso (A := A) (B := B) e W V hd
  have hq' : V.translate (mapPointing M N g t) (E q) = mapPointing M N g t' := by
    have hlabel : E q = ⟨e q.left, q.right⟩ := SemidirectProduct.ext (hE q).1 (hE q).2.1
    rw [hlabel, ← mapPointing_translate M N g W V e p hp
      (pairedWeylAction ψ e W V g h p h₂ he hgh hp) t q, hq]
  have hs : CompatibleSquare ψ ψ (l.trans l'.symm).toLinearMap (m.trans m'.symm).toLinearMap := by
    rw [hl q hq, hm (E q) hq', coordinateChange, coordinateChange]
    simpa only [map_inv, RootPairing.Equiv.weightEquiv_inv] using (hE q⁻¹).2.2
  exact ⟨hs, pairedHaarCoordinates ψ l l' m m' hs⟩

end Langlands.Ngo.Nonstandard
