import Langlands.Endoscopy.Weighted.FacetHeckeFormula
import Langlands.GroupScheme.Rational.MinimalParabolic
import Langlands.Representation.Hecke.DoubleCoset
import Langlands.BruhatTits.Unipotent.RationalPointCompactOpen

/-! # Realizing the generic Iwahori–Hecke algebra and Bernstein's module in one field

For the pointwise fixer `I` of an alcove, the generic Iwahori–Hecke algebra of the common
data is isomorphic to the convolution algebra of `I`-biinvariant test functions, with `T_n`
going to the indicator of the double coset of a lift of `n` divided by the volume of `I`.
Bernstein's module embeds into the right `I`-invariant functions with values in the group
algebra of the common flat, onto the `I`-invariants of the universal unramified principal
series: the sum of the `T_w` over the stabilizer of the special position goes to the
spherical function `g ↦ X^{H(g)}` and Bernstein's linear form becomes evaluation at `1`. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory
open Langlands.AlgebraicGeometry.PointTopology Langlands.Hecke
open scoped CategoryTheory.MonObj

universe i x y r u w

/-- **The Iwahori–Hecke algebra of a full fixer** (Iwahori–Matsumoto). For a regular
position `c₀` whose alcove has `v₀` in its closure, the pointwise fixer is compact open.
For any Haar measure `dg`, the generic
Iwahori–Hecke algebra over `ℂ` is isomorphic to the convolution algebra of test functions
biinvariant under the pointwise fixer `K` of its alcove, by an isomorphism sending `T_n` to the
indicator of `K g K` divided by the volume of `K`, for every lift `g` of `n`. -/
def IwahoriHeckeCornerStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ c₀ : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ → t.Regular c₀ → t.InClosure v₀ c₀ →
    ∀ (Y : Inherited t S W v₀ e P),
      letI : TopologicalSpace (rationalPoints Y.C.G) := rationalPointTopology F Y.C.G.X
      letI : IsTopologicalGroup (rationalPoints Y.C.G) :=
        rationalPoint_isTopologicalGroup F Y.C.G
      letI : T2Space F := Langlands.BruhatTits.localField_t2Space F
      letI : T2Space (rationalPoints Y.C.G) := rationalPoint_t2Space F Y.C.G
      letI : MeasurableSpace (rationalPoints Y.C.G) := borel _
      haveI : BorelSpace (rationalPoints Y.C.G) := ⟨rfl⟩
      ∃ (K : OpenSubgroup (rationalPoints Y.C.G))
        (hK : IsCompact (K : Set (rationalPoints Y.C.G))), K.toSubgroup = Y.C.alcoveFixer t c₀ ∧
      ∀ (dg : Measure (rationalPoints Y.C.G)) [dg.IsHaarMeasure],
        ∃ φ : t.Hecke v₀ c₀ ℂ ≃ₐ[ℂ] HeckeAlgebra.Corner dg K hK,
          ∀ (n : t.iwahoriWeyl v₀) (g : rationalPoints Y.C.G), Y.C.Lifts t n g →
            φ (t.heckeBasis v₀ c₀ ℂ n) = HeckeAlgebra.Corner.doubleCoset K hK dg g

/-- **Bernstein's module as Iwahori invariants of the principal series.** Let `c₀` be a base
point adapted to the parabolic roots `q`, `K` the pointwise fixer of its alcove and `dg` a Haar measure.
There is a linear map `Ψ` from the generic Iwahori–Hecke algebra over the group algebra of
the common flat of `T` to functions on the rational points, such that:
* its kernel is Bernstein's left ideal, so that it embeds Bernstein's module;
* its values are right `K`-invariant;
* left multiplication by `T_n` becomes the operator
  `f ↦ (g ↦ vol(K)⁻¹ ∫_{K g_n K} f(g y) dy)` for every lift `g_n` of `n`, coefficientwise;
* the sum of the `T_w` over the stabilizer of `v₀` goes to the spherical function
  `g ↦ X^{H(g)}` of the Iwasawa height `H` of `J`;
* evaluation at `1` is Bernstein's linear form, with unique expansion in the spherical Weyl basis;
* there is a minimal parabolic subgroup with its own Levi, contained in the
  parabolic subgroup of `J` and meeting the base compact inside `K`, for which the image is the space of
  right `K`-invariant functions `f` with `f(p g) = X^{H(p)} f(g)` for its rational points `p`.
  The image of the unit is supported on this minimal parabolic times `K` and takes value one at one. -/
def BernsteinRealizationStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ c₀ : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ → t.Adapted v₀ c₀ q →
    ∀ {Y : Inherited t S W v₀ e P} (J : Y.Parabolic T q),
      letI : TopologicalSpace (rationalPoints Y.C.G) := rationalPointTopology F Y.C.G.X
      letI : IsTopologicalGroup (rationalPoints Y.C.G) :=
        rationalPoint_isTopologicalGroup F Y.C.G
      letI : MeasurableSpace (rationalPoints Y.C.G) := borel _
      haveI : BorelSpace (rationalPoints Y.C.G) := ⟨rfl⟩
      ∀ (dg : Measure (rationalPoints Y.C.G)) [dg.IsHaarMeasure],
        ∃ Ψ : t.Hecke v₀ c₀ (t.Heights e T) →ₗ[t.Heights e T]
            (rationalPoints Y.C.G → t.Heights e T),
          (∀ h, Ψ h = 0 ↔ h ∈ t.bernsteinIdeal v₀ c₀ e T) ∧
          (∀ h g, ∀ z ∈ Y.C.alcoveFixer t c₀, Ψ h (g * z) = Ψ h g) ∧
          (∀ (n : t.iwahoriWeyl v₀) (g₀ : rationalPoints Y.C.G), Y.C.Lifts t n g₀ →
            ∀ h g (H : t.flat e T),
              (Ψ (t.heckeBasis v₀ c₀ (t.Heights e T) n * h) g).coeff H =
                (dg.real (Y.C.alcoveFixer t c₀ : Set (rationalPoints Y.C.G)))⁻¹ *
                  ∫ z in DoubleCoset.doubleCoset g₀ (Y.C.alcoveFixer t c₀ : Set (rationalPoints Y.C.G))
                    (Y.C.alcoveFixer t c₀ : Set (rationalPoints Y.C.G)), (Ψ h (g * z)).coeff H ∂dg) ∧
          Ψ (t.sphericalSum v₀ c₀ e T) = (fun g => AddMonoidAlgebra.single (J.heightVector g) 1) ∧
          (∀ h, Ψ h 1 = t.bernsteinForm v₀ c₀ e T h) ∧
          (∀ h : t.Hecke v₀ c₀ (t.Heights e T), ∃! c : t.Spherical v₀ →₀ t.Heights e T,
            Submodule.Quotient.mk (p := t.bernsteinIdeal v₀ c₀ e T) h =
              c.sum (fun n a => a • Submodule.Quotient.mk (t.heckeBasis v₀ c₀ _ n.1))) ∧
          ∃ (M₀ : GroupScheme (Spec (CommRingCat.of F))) (i₀ : M₀ ⟶ Y.C.G)
            (Q₀ : LocalParabolic Y.base.model i₀),
            IsMinimalParabolicSubgroup Q₀.p ∧
            SubgroupFunctor.range Q₀.p ≤ SubgroupFunctor.range J.Q.p ∧
            (rationalPoints.map Q₀.p).range ⊓ Y.base.model.integralPoints ≤ Y.C.alcoveFixer t c₀ ∧
            Ψ 1 1 = 1 ∧
            (∀ g, Ψ 1 g ≠ 0 → ∃ p ∈ (rationalPoints.map Q₀.p).range,
              ∃ z ∈ Y.C.alcoveFixer t c₀, g = p * z) ∧
            Set.range Ψ = {f | (∀ g, ∀ z ∈ Y.C.alcoveFixer t c₀, f (g * z) = f g) ∧
              ∀ p ∈ (rationalPoints.map Q₀.p).range, ∀ g,
                f (p * g) = AddMonoidAlgebra.single (J.heightVector p) 1 * f g}

end Langlands.Endoscopy.Weighted.Facet
