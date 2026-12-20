import Langlands.Endoscopy.Classical.ReflectionSquare
import Langlands.Endoscopy.Classical.ReflectionAsai
import Langlands.LocalFactor.NonabelianDualityReduction
import Langlands.WeilDeligne.Twist
import Langlands.Endoscopy.GenericIntertwining.InducedPairFactorsStatement
import Langlands.Representation.Twist.Coinduction

/-! # Spectral arguments of the two grades -/

noncomputable section
namespace Langlands.Endoscopy.ClassicalReflection.Tower
open Matrix Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure
open NonabelianSystem.DeligneHenniart

universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {k d : ℕ}

/-- Complex norm power on the parameter side in the arithmetic Frobenius convention. -/
def artinPower (F : PadicField.{u} p) (E : Extension F) (s : ℂ) : weilSubgroup F E →ₜ* ℂˣ :=
  (CommonClosureSpectral.character F E s)⁻¹

theorem artinPower_one (a : weilSubgroup F E) :
    (artinPower F E 1 a).val = ((artinNorm F E).norm a : ℂ) := by
  rw [artinPower, CommonClosureSpectral.character_one]
  change ((CommonClosureWeilDeligne.normCharacter F E a)⁻¹).val = _
  rw [Units.val_inv_eq_inv_val]
  exact (padicNorm_complex F a.val).symm

theorem artinPower_double (F : PadicField.{u} p) (E : Extension F) (s : ℂ) :
    artinPower F E (2*s) = (artinPower F E s) ^ 2 := by
  unfold artinPower CommonClosureSpectral.character
  rw [two_mul, SpectralTwist.character_add, ← pow_two, inv_pow]

theorem restrictChar_artinPower (F : PadicField.{u} p) (E : Extension F) (s : ℂ) :
    restrictChar E (artinPower F (baseExtension F) s) = artinPower F E s := by
  ext a
  rfl

variable (s : ℂ)

/-- A spectral shift before passing to the dual geometric pair. -/
def spectralL (X : LRep nonarchimedean (weilSubgroup F E) k) := twistL (artinPower F E s) X

theorem mixedL_spectral (X : LRep nonarchimedean (weilSubgroup F E) k)
    (Y : LRep nonarchimedean (weilSubgroup F E) d) :
    mixedL (spectralL s X) Y = spectralL s (mixedL X Y) := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  apply Units.ext
  unfold spectralL
  rw [twist_val]
  ext i j
  change (tensorGL ((twistL _ X).val x, (dualL Y).val x)).val i j =
    _ * (tensorGL (X.val x, (dualL Y).val x)).val i j
  rw [tensorGL_apply, tensorGL_apply, twist_val, Matrix.smul_apply, smul_eq_mul, mul_assoc]

theorem squareL_spectral (δ : ℂ) (X : LRep nonarchimedean (base F) k) :
    squareL δ (spectralL s X) = spectralL (2*s) (squareL δ X) := by
  rw [spectralL, squareL_twist, spectralL, artinPower_double]

theorem asaiL_spectral (n : ℕ) (h : Module.finrank F.Carrier E.field = 2) (w : base F)
    (hw : w ∉ sub F E) (X : LRep nonarchimedean (weilSubgroup F E) k) :
    asaiL n h w hw (spectralL s X) = spectralL (2*s) (asaiL n h w hw X) := by
  rw [spectralL, ← restrictChar_artinPower, asaiL_twist, spectralL, artinPower_double]

/-- A parameter shift by `s` twists the geometric pair by the actual spectral character at `s`.
The same identity map intertwines the nilpotent operators. -/
def spectralFactorEquiv (X : LRep nonarchimedean (weilSubgroup F E) k) :
    WeilDeligneRepresentation.Equiv (artinFactorPair.{u,v} F E (spectralL s X))
      (WeilDeligneRepresentation.twist (CommonClosureSpectral.character F E s).toMonoidHom
        (artinFactorPair.{u,v} F E X)) := by
  let V := ULift.{max u v} (Fin k → ℂ)
  refine ⟨Representation.Equiv.mk (LinearEquiv.refl ℂ (Module.Dual ℂ V)) ?_, ?_⟩
  · intro a
    apply LinearMap.ext
    intro L
    let ℓ : Module.Dual ℂ V := L
    apply LinearMap.ext
    intro v
    let e := wdCoordinates.{max u v} k
    let x := (a⁻¹,(geometricNorm F E).diagonal a⁻¹)
    change ℓ (e (((twistL (artinPower F E s) X).val x).val) v) =
      (CommonClosureSpectral.character F E s a).val • ℓ (e (X.val x).val v)
    rw [twist_val]
    have h : artinPower F E s (weilProj nonarchimedean _ x) = CommonClosureSpectral.character F E s a := by
      change (CommonClosureSpectral.character F E s a⁻¹)⁻¹ = _
      rw [map_inv, inv_inv]
    rw [h, map_smul]
    exact map_smul ℓ (CommonClosureSpectral.character F E s a).val (e (X.val x).val v)
  · apply LinearMap.ext
    intro L
    let ℓ : Module.Dual ℂ V := L
    apply LinearMap.ext
    intro v
    let e := wdCoordinates.{max u v} k
    change -ℓ (e (deligneMonodromy (twistL (artinPower F E s) X)) v) =
      -ℓ (e (deligneMonodromy X) v)
    rw [deligneMonodromy_twistL]

open GenericIntertwining CommonClosureWeilDeligne

private def induceTwist {G : Type*} [Group G] {ν : G →* ℂˣ} (S : Subgroup G) [S.FiniteIndex]
    (χ : G →* ℂˣ) (A : WeilDeligneRepresentation ℂ S (ν.comp S.subtype)) :
    WeilDeligneRepresentation.Equiv
      (WeilDeligneRepresentation.induce (ν := ν) S
        (WeilDeligneRepresentation.twist (χ.comp S.subtype) A))
      (WeilDeligneRepresentation.twist χ (WeilDeligneRepresentation.induce (ν := ν) S A)) := by
  refine ⟨coindTwistEquiv S.subtype χ A.representation, ?_⟩
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext g
  let z : A := f.val g
  change ((χ g)⁻¹).val • ((ν g).val • A.monodromy z) =
    (ν g).val • A.monodromy (((χ g)⁻¹).val • z)
  rw [map_smul, smul_comm]

/-- The mixed shift remains `s` after induction to the base field with weighted monodromy. -/
def mixedSpectralEquiv (X : LRep nonarchimedean (weilSubgroup F E) k)
    (Y : LRep nonarchimedean (weilSubgroup F E) d) :
    WeilDeligneRepresentation.Equiv
      (inducedPair F (baseExtension F) E bot_le (artinFactorPair.{u,v} F E (mixedL (spectralL s X) Y)))
      (WeilDeligneRepresentation.twist (CommonClosureSpectral.character F (baseExtension F) s).toMonoidHom
        (inducedPair F (baseExtension F) E bot_le (artinFactorPair.{u,v} F E (mixedL X Y)))) := by
  rw [mixedL_spectral]
  let ι := (nestedWeilEquiv F (baseExtension F) E bot_le).toMonoidHom
  let ν := (normCharacter F (baseExtension F)).toMonoidHom
  exact (WeilDeligneRepresentation.induceEquiv (ν := ν) (sub F E)
    (WeilDeligneRepresentation.restrictEquiv ι (spectralFactorEquiv.{u,v} s (mixedL X Y)))).trans
    (induceTwist (ν := ν) (sub F E) (CommonClosureSpectral.character F (baseExtension F) s).toMonoidHom
      (WeilDeligneRepresentation.restrict ι (artinFactorPair.{u,v} F E (mixedL X Y))))

/-- The pure shift in the signed square case. -/
def squareSpectralEquiv (δ : ℂ) (X : LRep nonarchimedean (base F) k) :
    WeilDeligneRepresentation.Equiv
      (artinFactorPair.{u,v} F (baseExtension F) (squareL δ (spectralL s X)))
      (WeilDeligneRepresentation.twist (CommonClosureSpectral.character F (baseExtension F) (2*s)).toMonoidHom
        (artinFactorPair.{u,v} F (baseExtension F) (squareL δ X))) := by
  rw [squareL_spectral]
  exact spectralFactorEquiv (2*s) (squareL δ X)

/-- The pure shift in the quadratic case. -/
def asaiSpectralEquiv (n : ℕ) (h : Module.finrank F.Carrier E.field = 2) (w : base F)
    (hw : w ∉ sub F E) (X : LRep nonarchimedean (weilSubgroup F E) k) :
    WeilDeligneRepresentation.Equiv
      (artinFactorPair.{u,v} F (baseExtension F) (asaiL n h w hw (spectralL s X)))
      (WeilDeligneRepresentation.twist (CommonClosureSpectral.character F (baseExtension F) (2*s)).toMonoidHom
        (artinFactorPair.{u,v} F (baseExtension F) (asaiL n h w hw X))) := by
  rw [asaiL_spectral]
  exact spectralFactorEquiv (2*s) (asaiL n h w hw X)

end Langlands.Endoscopy.ClassicalReflection.Tower
