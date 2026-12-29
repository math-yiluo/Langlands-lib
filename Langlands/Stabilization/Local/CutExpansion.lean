import Langlands.Stabilization.Local.CutOperator
import Langlands.Stabilization.Local.HeightModulation

/-! # Compact trace expansion on the visible part of a realized spectrum -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4400000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj RealInnerProductSpace FourierTransform ContDiff
open Langlands.Global Langlands.GroupScheme Langlands.Stabilization.Spectral

namespace Langlands.Stabilization.Local.CutExpansion
open LeviPeak

universe v w

/-- Retain only nonzero coefficients, unramified off the specified set,
whose representation has nonzero character on some test of these types. -/
abbrev Rows {F : Type} [Field F] [NumberField F]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] {D : AdelicTwist F M}
    {K : AdelicLevels F M} {ram : Finset (FinitePlace F)} {I : Type w}
    (S : AdelicSpectrum.{v,w} D K ram I) (d : I → ℂ) (V : Finset (FinitePlace F))
    (T : TestTypes (K.full D)) :=
  {i // d i ≠ 0 ∧ (S.rep i).UnramifiedOff K V ∧ (S.rep i).TraceOnTypes (K.full D).subtype T}

/-- For one system of compact types, extract the finite label fibres
and expand the normalized compact traces as convolutions of the uncut rows. -/
def Statement : Prop :=
  HeightModulation.Statement.{v,w} → CutOperator.Statement.{v} →
  ∀ {F : Type} [Field F] [NumberField F]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom] {D : AdelicTwist F M}
    {K : AdelicLevels F M} {ram V : Finset (FinitePlace F)} {I : Type w}
    (S : AdelicSpectrum.{v,w} D K ram I) (d : I → ℂ) (N : AdelicSpectralNorms D)
    (L : AdelicDiscreteModel D), L.Realizes K S N d → ram ⊆ V →
    ∀ (h : Cut L) (T : TestTypes (K.full D)),
      (∀ X, ContDiff ℝ ∞ (h.b X)) → (∀ X, T.Contains (K.full D).subtype (h.test X).val) →
      ∃ l : Rows S d V T → Labels D K V,
        (∀ i, (l i).1 = S.infinitesimal i.val ∧
          (S.rep i.val).HasSphericalLabel K V (l i).2) ∧
        (∀ j, Finite {i // l i = j}) ∧
        (∀ X p, ∃ f : D.Test,
          (∀ y, f.val y = (𝐞 (-⟪L.B.height y, p⟫) : ℂ) * (h.test X).val y) ∧
          T.Contains (K.full D).subtype f.val ∧ ∀ j : Labels D K V,
            HasSum (fun i : {i // l i = j} => d i.val.val * (S.rep i.val.val).character f)
              (L.value K V j.1 j.2 (h.test X) p)) ∧
        ∀ A : ∀ i : Rows S d V T, L.A → finiteRankEnd (S.rep i.val).core,
          (∀ i, CutOperator.Uncut h (S.rep i.val) (A i)) →
          let g := fun (i : Rows S d V T) u => d i.val * FiniteRankEnd.trace (A i u)
          ∀ j : Labels D K V, ∀ X p,
            HasSum (fun i : {i // l i = j} => ∫ u, g i.val u * 𝓕 (h.b X) (p - u))
              (L.value K V j.1 j.2 (h.test X) p)

#check Rows
#check Statement

end Langlands.Stabilization.Local.CutExpansion
