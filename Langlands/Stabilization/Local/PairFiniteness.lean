import Langlands.Stabilization.Local.EndoscopicFibre
import Langlands.Stabilization.Local.EllipticFiniteness

/-! # Torus coordinates on the endoscopic fibre in X.7.5 -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.PairFiniteness

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.Data Endoscopy.Parameter
open Endoscopy.Nonstandard DualTwist TwistedTerms WeilLocalization
open Global Global.AdelicFunctoriality Global.CompletionPadic ClassFieldTheory.Global

universe u i x y

variable {W Γ : Type*} [Group W] [TopologicalSpace W] [Group Γ]
  {D : BasedDatum} {θ : basedAutomorphisms D.datum D.base}
  {σ : Γ →* D.datum.Aut} {hσ : ∀ g, Commute (σ g) θ.val}
  {q : W →* Γ} {L : TwistedMatrixLGroup W} {b : W → ComplexGL L.n}

/-- Common dual torus and lifts of its Weil action, without requiring the lifts
to form a homomorphic section. -/
structure Frame (D : BasedDatum) (θ : basedAutomorphisms D.datum D.base)
    (σ : Γ →* D.datum.Aut) (q : W →* Γ) (L : TwistedMatrixLGroup W) where
  e : DualTorus D →* ComplexGL L.n
  injective : Function.Injective e
  dual : ∀ t, e t ∈ L.dual
  central : ∀ t ∈ dualCentre D, e t ∈ center L.toMatrixLGroup
  twist : ∀ t, L.twist * e t = e (dualAction D θ.val t) * L.twist
  lift : W → ComplexGL L.n
  mem : ∀ w, (lift w, w) ∈ L.group
  action : ∀ w t, lift w * e t = e (dualAction D (σ (q w)) t) * lift w

/-- Matrix conditions relating the two components of a cocycle to the
endoscopic element and the subgroup over each Weil element. -/
structure Aligned (R : Frame D θ σ q L) (N : EndoscopicDatum L b)
    (k : ComplexGL L.n) (x : Cocycle (terms D θ σ hσ) q) : Prop where
  dual : k ∈ L.dual
  element : ∀ s, QuotientGroup.mk' (dualCentre D) s = x.b →
    ∃ z ∈ center L.toMatrixLGroup, k * N.s * k⁻¹ = z * (R.e s * L.twist)
  lifts : ∀ w t, project D θ t = x.f w →
    (k⁻¹ * ((R.e t)⁻¹ * R.lift w) * k, w) ∈ N.group

variable {F : Type u} [Field F] {M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom M.X.hom] {α : M ≅ M}

/-- A point and an identification of the dual torus for each pair. For one
datum, an automorphism identifying the torus maps carries the chosen point
to the geometric class of the other chosen point. -/
structure Marking (R : Frame D θ σ q L) (A : EllipticCharts α L b) (g : Regular α) where
  point : ∀ p : XE A g, (A.charts p.1).Points g
  represents : ∀ p, (A.charts p.1).orbitOf g (point p) = p.2
  k : XE A g → ComplexGL L.n
  transport : ∀ d (r s : (A.charts d).Orbits g) (z : d.val.val.aut),
    k ⟨d, s⟩ * z.val * (k ⟨d, r⟩)⁻¹ ∈ R.e.range →
      geometricConjugate (A.charts d).twist
        (((A.charts d).lift (z : d.val.val.Out)).map (point ⟨d, r⟩).val.val)
        (point ⟨d, s⟩).val.val

/-- Finiteness of the endoscopic fibre and separation by localization and
the splitting character, for compatible geometric and dual coordinates. -/
def Statement : Prop :=
  ∀ {c : FundamentalClass.ClassFamily.{u}} {F : Type u} [Field F] [NumberField F]
    {Ω : Type u} [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {h : FundamentalClass.Restriction c}
    (S : WeilMapSystem c F Ω h) (E : FiniteGaloisIntermediateField F Ω)
    (D : BasedDatum.{i,x,y}) (θ : basedAutomorphisms D.datum D.base)
    (σ : (E ≃ₐ[F] E) →* D.datum.Aut) (hσ : ∀ g, Commute (σ g) θ.val)
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] {α : M ≅ M}
    {L : TwistedMatrixLGroup S.WeilGroup} {b : S.WeilGroup → ComplexGL L.n}
    (R : Frame D θ σ (projection S E) L) (A : EllipticCharts α L b) (g : Regular α)
    (B : Marking R A g) (P : XE A g → SplittingFiniteness.Parameter S E D θ σ hσ),
    (∀ p, ∃ x, Quotient.mk _ x = (P p).val ∧ Aligned R p.1.val.val (B.k p) x) →
    Function.Injective P ∧
    (∀ (V : Finset (FinitePlace F)) (a : (projection S E).ker →* dualCentre D),
      IsOfFinOrder θ.val → EllipticFiniteness.Elliptic D θ σ →
      (∀ p, P p ∈ SplittingFiniteness.bounded S E D θ σ hσ V a) → Finite (XE A g)) ∧
    ∀ v : FinitePlace F, Subsingleton (FinitePlacesAbove E v) →
      ∀ j : Weil.Local.localWeilGroup (padicField v) →ₜ* S.WeilGroup, S.IsLocalWeilMap v j →
        Function.Injective (fun p => (localize j (P p).val, character (P p).val)) ∧
        ∀ p r, localize j (P p).val = localize j (P r).val →
          p = r ∨ ∀ V : Finset (FinitePlace F), ∃ w ∉ SplittingFiniteness.above E V,
            ∃ t : (FiniteCompletion E w)ˣ, ∃ z,
              WeilAbelianization.toClasses S E z = finiteClassInclusion E w t ∧
              SplittingFiniteness.sharpValue (P p) z ≠ SplittingFiniteness.sharpValue (P r) z

end Langlands.Stabilization.Local.PairFiniteness
