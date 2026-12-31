import Langlands.Stabilization.Elliptic.AdelicTorusDuality
import Langlands.Global.NumberFieldAdeleTensorNorm
import Langlands.Galois.RestrictedRamification.PlaceEmbeddings
import Langlands.GroupScheme.GaloisPointDescent

/-! # Localization of adelic torus cohomology -/

noncomputable section

universe u

open _root_.CategoryTheory _root_.AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Elliptic

open Global GroupScheme Galois Endoscopy Endoscopy.LocalDuality

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Local

variable (F : Type u) [Field F] [NumberField F] (L : Type u) [Field L] [Algebra F L]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- Points of `T` over an algebraic closure of the extension `L` of `F`. -/
def LocalPoints : Type u :=
  GroupScheme.affinePoints T.toGrp (CommAlgCat.of F (AlgebraicClosure L))

instance : CommGroup (LocalPoints F L T) :=
  inferInstanceAs (CommGroup (GroupScheme.affinePoints T.toGrp (CommAlgCat.of F (AlgebraicClosure L))))

/-- The Galois group of `L` acts through automorphisms of `AlgebraicClosure L` over `F`. -/
instance : MulDistribMulAction Gal(AlgebraicClosure L/L) (LocalPoints F L T) :=
  letI : MulDistribMulAction (AlgebraicClosure L ≃ₐ[F] AlgebraicClosure L) (LocalPoints F L T) :=
    GaloisPoint.coefficientAction F (AlgebraicClosure L) T.toGrp
  MulDistribMulAction.compHom _ (AlgEquiv.restrictScalarsHom F)

end Local

section Local

variable (F : Type) [Field F] [NumberField F] (L : Type) [Field L] [Algebra F L]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- Local first cohomology `H¹(L, T)`, with locally constant cocycles. -/
abbrev LocalTorusH1 :=
  StableOrbit.LocallyConstantH1 Gal(AlgebraicClosure L/L) (LocalPoints F L T)

/-- A homomorphism of commutative group schemes on the local points. -/
def localPointMap {T U : CommGroupScheme (Spec (CommRingCat.of F))} (f : T ⟶ U) :
    LocalPoints F L T →* LocalPoints F L U :=
  GroupScheme.affinePointsTarget T.toGrp (CommGroupScheme.groupHom f)
    (CommAlgCat.of F (AlgebraicClosure L))

/-- The projection `F̄ ⊗ 𝔸_F → L̄`, given by `j` on `F̄` and by `p` on the adeles. -/
def localProjection (p : Adeles F →ₐ[F] L) (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L) :
    AlgebraicClosure F ⊗[F] Adeles F →ₐ[F] AlgebraicClosure L :=
  Algebra.TensorProduct.lift j ((IsScalarTower.toAlgHom F L (AlgebraicClosure L)).comp p)
    fun _ _ => Commute.all _ _

/-- The local projection on points over the geometric adeles. -/
def localPoint (p : Adeles F →ₐ[F] L) (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L) :
    OverAdeles F T.toGrp →* LocalPoints F L T :=
  Lie.affineMap T.toGrp (localProjection F L p j)

/-- `c` is the local class of the adelic cochain `b`: it is represented by the cocycle
`σ ↦ localPoint F L T p j (b (d σ))`, where `d` is the decomposition homomorphism of `j`. -/
def IsLocalComponent (p : Adeles F →ₐ[F] L) (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L)
    (b : Gal(AlgebraicClosure F/F) → OverAdeles F T.toGrp) (c : LocalTorusH1 F L T) : Prop :=
  ∃ (z : TwistedConjugacy.Cocycle Gal(AlgebraicClosure L/L) (LocalPoints F L T))
    (hz : IsLocallyConstant z.val),
    lcClass z hz = c ∧ ∀ σ, z.val σ = localPoint F L T p j (b (decompositionMonoidHom L j σ))

end Local

section Places

variable (F : Type) [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- Locally constant cocycles with values in points over the geometric adeles. -/
def IsAdelicCocycle (b : Gal(AlgebraicClosure F/F) → OverAdeles F T.toGrp) : Prop :=
  IsLocallyConstant b ∧ ∀ σ τ, b (σ * τ) =
    b σ * TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F) T.toGrp σ (b τ)

/-- The decomposition homomorphism at a finite place, as in `kottwitzGroup`. -/
abbrev finiteDecomposition (v : HeightOneSpectrum (𝓞 F)) :
    Gal(AlgebraicClosure (v.adicCompletion F)/v.adicCompletion F) →*
      Gal(AlgebraicClosure F/F) :=
  decompositionMonoidHom (v.adicCompletion F) ((PlaceEmbeddings.standard F).finite v)

/-- The decomposition homomorphism at a real place, as in `kottwitzGroup`. -/
abbrev realDecomposition (w : {w : NumberField.InfinitePlace F // w.IsReal}) :
    Gal(AlgebraicClosure w.1.Completion/w.1.Completion) →* Gal(AlgebraicClosure F/F) :=
  decompositionMonoidHom w.1.Completion ((PlaceEmbeddings.standard F).infinite w.1)

/-- The class of an adelic cochain at a finite place. -/
abbrev IsFiniteComponent (v : HeightOneSpectrum (𝓞 F))
    (b : Gal(AlgebraicClosure F/F) → OverAdeles F T.toGrp)
    (c : LocalTorusH1 F (v.adicCompletion F) T) : Prop :=
  IsLocalComponent F (v.adicCompletion F) T (adeleFiniteEvaluation F v)
    ((PlaceEmbeddings.standard F).finite v) b c

/-- The class of an adelic cochain at a real place. -/
abbrev IsRealComponent (w : {w : NumberField.InfinitePlace F // w.IsReal})
    (b : Gal(AlgebraicClosure F/F) → OverAdeles F T.toGrp)
    (c : LocalTorusH1 F w.1.Completion T) : Prop :=
  IsLocalComponent F w.1.Completion T (adeleInfiniteEvaluation F w.1)
    ((PlaceEmbeddings.standard F).infinite w.1) b c

end Places

/-- Three consequences of the direct sum description in Kottwitz (1986), §2.3, p. 376.
The finite components of an adelic cocycle are trivial almost everywhere. Triviality
at every finite and real place implies that the cocycle is a coboundary. Every finitely
supported family of local classes occurs. -/
def AdelicTorusLocalizationStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F))),
    IsTorus T.toGrp →
    (∀ b, IsAdelicCocycle F T b → ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
      ∀ v ∉ S, ∀ c, IsFiniteComponent F T v b c → c = 1) ∧
    (∀ b, IsAdelicCocycle F T b →
      (∀ v c, IsFiniteComponent F T v b c → c = 1) →
      (∀ w c, IsRealComponent F T w b c → c = 1) →
      ∃ t : OverAdeles F T.toGrp, ∀ σ, b σ =
        t * (TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F) T.toGrp σ t)⁻¹) ∧
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F)))
      (cF : ∀ v : HeightOneSpectrum (𝓞 F), LocalTorusH1 F (v.adicCompletion F) T)
      (cR : ∀ w : {w : NumberField.InfinitePlace F // w.IsReal}, LocalTorusH1 F w.1.Completion T),
      (∀ v ∉ S, cF v = 1) → ∃ b, IsAdelicCocycle F T b ∧
        (∀ v, IsFiniteComponent F T v b (cF v)) ∧ ∀ w, IsRealComponent F T w b (cR w)

end Langlands.Stabilization.Elliptic
