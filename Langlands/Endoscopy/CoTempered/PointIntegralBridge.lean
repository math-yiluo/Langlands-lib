import Langlands.Endoscopy.GenericIntertwining.SameLeviFamily
import Langlands.Endoscopy.CoTempered.MaximalValues
import Langlands.Representation.Plancherel.ParabolicIntertwiningStatement

/-! # Restriction to the rational point model of a same-Levi integral -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure TensorProduct
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Plancherel Plancherel.StandardIntertwining Aubert.General

universe g r u v₀

variable {X : Type g} [Group X] [TopologicalSpace X] [LocallyCompactSpace X]
  [NonarchimedeanGroup X] {K₀ : OpenSubgroup X} (Y : Series.{g,r,0} ℂ K₀)
  (w : Lift Y.D Y.D) [MeasurableSpace (WeylQuotient Y.D.N w.pullback.N 1)]
  (vol : Measure (WeylQuotient Y.D.N w.pullback.N 1))

/-- Restriction of the inducing model, sections, smooth tests and integration
variable to a point group. The ambient group need not be connected. -/
structure PointRestriction {H : Type u} [Group H] [TopologicalSpace H]
    [LocallyCompactSpace H] [NonarchimedeanGroup H] {P M U U' : Subgroup H}
    (h : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set H))
    (K : OpenSubgroup H) {I : Type u} (ν : I → (M →* ℝ≥0ˣ))
    (χ : ℂ → unramifiedCharacters ν) (π : SmoothRep.{0,u,v₀} ℂ M)
    [MeasurableSpace (QuotientSpace (U := U) U')]
    (qν : Measure (QuotientSpace (U := U) U')) where
  inclusion : H →* X
  compact : ∀ k : K, inclusion k ∈ K₀
  value : π ≃ₗ[ℂ] Y.A
  restrict : ∀ s, (Y.induced s).Sec →ₗ[ℂ] UnramifiedLeviInduction h hU ν (χ s) π
  eval : ∀ s f x, value ((restrict s f).1.1 x) = f.1.1 (inclusion x)
  tests : ∀ s (l : SmoothDual (Y.family s)),
    ∃ l' : SmoothDual (π.twist (χ s).val.toMonoidHom
      (unramifiedCharacter_isOpen_ker ν (χ s))).representation,
    ∀ z, l'.val z = l.val (value z)
  quotient : WeylQuotient Y.D.N w.pullback.N 1 → QuotientSpace (U := U) U'
  measure : MeasurePreserving quotient vol qν
  representatives : ∀ y : w.pullback.N, ∃ u : U',
    quotient (Quotient.mk _ y) = Quotient.mk _ u ∧ inclusion u = y

set_option maxHeartbeats 2400000 in
/-- Existence of a compatible actual point presentation, including the
positive direction of the parameter on all roots separating the parabolics. -/
def PointPresentation (Y : Series.{g,r,0} ℂ K₀) (w : Lift Y.D Y.D)
    [MeasurableSpace (WeylQuotient Y.D.N w.pullback.N 1)]
    (vol : Measure (WeylQuotient Y.D.N w.pullback.N 1)) : Prop :=
  ∃ (F : Type u) (_ : Field F) (_ : ValuativeRel F) (_ : TopologicalSpace F)
    (_ : IsNonarchimedeanLocalField F)
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G),
    haveI := hG.isAffineHom
    haveI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    haveI := hG.smooth
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    letI : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
    ∃ (_ : LocallyCompactSpace (rationalPoints G)) (_ : NonarchimedeanGroup (rationalPoints G))
      (_ : T2Space (rationalPoints G))
      (A : CommGroupScheme (Spec (CommRingCat.of F)))
      (M P P' Q U U' V : GroupScheme (Spec (CommRingCat.of F)))
      (_ : IsAffine M.X.left) (_ : LocallyOfFiniteType M.X.hom)
      (p : P ⟶ G) (l : M ⟶ P) (p' : P' ⟶ G) (l' : M ⟶ P')
      (a : A.toGrp ⟶ M) (n : U ⟶ P) (n' : U' ⟶ P') (q : Q ⟶ G) (v : V ⟶ Q)
      (r : ParabolicRootPresentation p l a) (r' : ParabolicRootPresentation p' l' a)
      (_hLevi : l ≫ p = l' ≫ p')
      (_hn : LeviSubgroup.IsGeometricUnipotentRadical n)
      (_hn' : LeviSubgroup.IsGeometricUnipotentRadical n')
      (_hQ : (Dynamic.parabolic
        (CommGroupScheme.groupHom (-r'.splitComponentCocharacter) ≫ a ≫ l' ≫ p')).IsRepresentedBy q)
      (_hv : LeviSubgroup.IsGeometricUnipotentRadical v),
      letI : Mono r.data.i.hom.hom.left :=
        r.isCompatible.maximalSplit.isSplitSubtorus.mono
      letI : Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left := by
        let := r.isCompatible.splitComponent.1.isSplitSubtorus.mono
        let := r.isCompatible.levi.isClosedSubgroup.mono
        let := r.isCompatible.parabolic.isClosedSubgroup.mono
        have : Mono (a ≫ l ≫ p).hom.hom.left := by
          change Mono (a.hom.hom.left ≫ l.hom.hom.left ≫ p.hom.hom.left)
          infer_instance
        exact mono_of_mono_fac
          (congrArg (fun z => z.hom.hom.left) r.isCompatible.factor_comp)
      ∃ (_ : Fintype (relativeWeylGroup r.data.i)),
        let B := weylInducedCharacterForm r.isCompatible.splitComponent.1.isSplitSubtorus.1
          r.isCompatible.maximalSplit.isSplitSubtorus.1 r.data.f r.data.i
        let Ppt := (SubgroupFunctor.range p).carrier
          (Over.mk (𝟙 (Spec (CommRingCat.of F))))
        let P'pt := (SubgroupFunctor.range p').carrier
          (Over.mk (𝟙 (Spec (CommRingCat.of F))))
        let Mpt := parabolicLeviPointSubgroup p l
        let Upt := (SubgroupFunctor.range (n ≫ p)).carrier
          (Over.mk (𝟙 (Spec (CommRingCat.of F))))
        let U'pt := (SubgroupFunctor.range (n' ≫ p')).carrier
          (Over.mk (𝟙 (Spec (CommRingCat.of F))))
        ∃ (h : IsSemidirectDecomposition Ppt Mpt Upt) (hU : IsClosed (Upt : Set (rationalPoints G)))
          (h' : IsSemidirectDecomposition P'pt Mpt U'pt)
          (hU' : IsClosed (U'pt : Set (rationalPoints G)))
          (hP : IsClosed (Ppt : Set (rationalPoints G)))
          (hP' : IsClosed (P'pt : Set (rationalPoints G)))
          (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
          (hPK : ∀ g : rationalPoints G, ∃ p : Ppt, ∃ k : K,
            g = (p : rationalPoints G) * (k : rationalPoints G))
          (hP'K : ∀ g : rationalPoints G, ∃ p : P'pt, ∃ k : K,
            g = (p : rationalPoints G) * (k : rationalPoints G))
          (hr : Continuous h.projection) (hr' : Continuous h'.projection),
          let ν := parabolicLeviRationalNormCharacters r
          ∃ (_ : MeasurableSpace U'pt) (_ : BorelSpace U'pt)
            (_ : MeasurableSpace (Upt.subgroupOf U'pt)) (_ : BorelSpace (Upt.subgroupOf U'pt))
            (_ : MeasurableSpace (QuotientSpace (U := Upt) U'pt))
            (_ : BorelSpace (QuotientSpace (U := Upt) U'pt))
            (qν : Measure (QuotientSpace (U := Upt) U'pt))
            (μU' : Measure U'pt) (μI : Measure (Upt.subgroupOf U'pt))
            (_ : IsHaarMeasure μU') (_ : μU'.Regular) (_ : IsMulRightInvariant μU')
            (_ : IsHaarMeasure μI) (_ : μI.Regular) (_ : IsMulRightInvariant μI)
            (hqν : QuotientIntegration.IsCompatible (Upt.subgroupOf U'pt) μU' μI qν)
            (π : SmoothRep.{0, u, v₀} ℂ Mpt),
            π.IsAdmissible ∧ π.HasFiniteLength ∧
            ∃ χ : ℂ → unramifiedCharacters ν,
            (∀ m, ∃ b : ℝ, ∀ s, ((χ s).val m : ℂ) = Complex.exp (s * b)) ∧
            (∃ c : ℝ, 0 < c ∧ ∀ (s : ℂ), 0 ≤ s.re → ∀ α ∈ relativeRoots (a ≫ l ≫ p),
              0 < latticePairing A α r.splitComponentCocharacter →
              latticePairing A α r'.splitComponentCocharacter < 0 →
              c * s.re ≤ B (SplitTorus.normalizedRealPart
                r.isCompatible.splitComponent.1.isSplitSubtorus.1
                ((χ s).val.toMonoidHom.comp (parabolicSplitComponentPointHom r)))
                ((1 : ℝ) ⊗ₜ[ℤ] α)) ∧
            Nonempty (PointRestriction Y w vol h hU K ν χ π qν)

/-- On a right half-plane the value at the identity is an entire numerator
on compact inputs divided by one nonvanishing entire function. -/
def PointIntegral (Y : Series.{g,r,0} ℂ K₀) (w : Lift Y.D Y.D)
    [MeasurableSpace (WeylQuotient Y.D.N w.pullback.N 1)]
    (vol : Measure (WeylQuotient Y.D.N w.pullback.N 1)) : Prop :=
  ∃ (C : ℝ) (d : ℂ → ℂ) (L : ℂ → CompactInductionPicture Y.D.split K₀ Y.A →ₗ[ℂ] Y.A),
    AnalyticOnNhd ℂ d Set.univ ∧ (∀ s : ℂ, C < s.re → d s ≠ 0) ∧
    (∀ f (l : Module.Dual ℂ Y.A), AnalyticOnNhd ℂ (fun s => l (L s f)) Set.univ) ∧
    ∀ s : ℂ, C < s.re → ∀ f : (Y.induced s).Sec,
      HasWeylIntegral (Y.family s) Y.D.N w.pullback.N 1 vol f.1.1 1
        ((d s)⁻¹ • L s (Y.picture s f))

/-- Restrict Waldspurger IV.1.1 to the line and transfer the resulting
compact numerator at the identity across the group and measure identifications. -/
def PointIntegralBridgeStatement : Prop :=
  ∀ {X : Type g} [Group X] [TopologicalSpace X] [LocallyCompactSpace X]
    [NonarchimedeanGroup X] {K₀ : OpenSubgroup X} (Y : Series.{g,r,0} ℂ K₀)
    (w : Lift Y.D Y.D) [MeasurableSpace (WeylQuotient Y.D.N w.pullback.N 1)]
    (vol : Measure (WeylQuotient Y.D.N w.pullback.N 1)),
    PointPresentation.{g,r,u,v₀} Y w vol → PointIntegral Y w vol

end Langlands.Endoscopy.CoTempered.MainDiagram
