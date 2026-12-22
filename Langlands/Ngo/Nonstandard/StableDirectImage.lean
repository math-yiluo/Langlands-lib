import Langlands.Ngo.Nonstandard.StableGrading
import Langlands.Ngo.Nonstandard.DirectImageWeights
import Langlands.Ngo.Nonstandard.PinnedProduct
import Langlands.Ngo.Nonstandard.GradedGlobalization
import Langlands.Geometry.Perverse.SmoothPurityProof

/-! # Stable arithmetic direct images in the paired comparison -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

universe u v₁ v₂ r b v i j y z p q s t l m n o a w
open AlgebraicGeometry CategoryTheory MonoidalCategory Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Counting

attribute [local instance 30000] adicDerived

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

/-- An arithmetic complex and an action of a finite abelian group on the
geometric pullbacks of its perverse cohomology. -/
structure PerverseAction (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] where
  total : Db ℓ X.left
  Γ : Type v₁
  [group : CommGroup Γ]
  [finite : Finite Γ]
  action : ∀ n, Γ →* End ((stablePull ℓ X).obj (perverseGrading X.hom total n))

attribute [local instance] PerverseAction.group PerverseAction.finite

variable (D : PerverseAction.{u,v₁} ℓ X) (E : PerverseAction.{u,v₂} ℓ X)

/-- Realization of the stable part over the ground field. -/
def PerverseAction.Stable (B : ℤ → Heart ℓ X.left) : Prop :=
  IsStableGrading ℓ X (perverseGrading X.hom D.total) D.action B

/-- A graded embedding of the total image into the proper direct image
of constant coefficients from a smooth scheme of pure dimension. -/
def PerverseAction.HasSmoothModel : Prop :=
  ∃ (M : Over (Spec (.of k))) (_ : LocallyOfFiniteType M.hom) (_ : QuasiCompact M.hom)
    (_ : IsSeparated M.hom) (d : ℕ) (_ : SmoothOfRelativeDimension d M.hom)
    (f : M ⟶ X) (_ : IsProper f.left) (r : PushStable ℓ f.left),
    IsGradedSubobject X D.total ((push ℓ f.left r).obj (𝟙_ (Db ℓ M.left)))

/-- Existence of arithmetic stable gradings on both sides with a common
semisimplification in every degree. -/
def StableComparison : Prop :=
  ∃ K L, D.Stable K ∧ E.Stable L ∧ GradedComparison K L

variable {D E} {C F : Db ℓ X.left}

omit [IsSeparated X.hom] in
theorem PerverseAction.Stable.subobject (hc : D.Stable (perverseGrading X.hom C)) :
    IsGradedSubobject X C D.total := by
  intro n
  obtain ⟨r, _⟩ := hc n
  exact ⟨r.i, inferInstance⟩

omit [IsSeparated X.hom] in
/-- A derived retract suffices, in particular an identification of the
total complex with the given proper direct image. -/
theorem PerverseAction.hasSmoothModel_of_retract
    {M : Over (Spec (.of k))} [LocallyOfFiniteType M.hom] [QuasiCompact M.hom]
    [IsSeparated M.hom] (d : ℕ) [SmoothOfRelativeDimension d M.hom]
    (f : M ⟶ X) [IsProper f.left] (r : PushStable ℓ f.left)
    (e : Retract D.total ((push ℓ f.left r).obj (𝟙_ (Db ℓ M.left)))) :
    D.HasSmoothModel :=
  ⟨M, inferInstance, inferInstance, inferInstance, d, inferInstance,
    f, inferInstance, r, isGradedSubobject_of_retract e⟩

/-- Weight zero of the constant sheaf follows from smooth purity. -/
theorem PerverseAction.HasSmoothModel.pureFactors (hD : D.HasSmoothModel)
    (hs : SimpleMixedPureStatement.{u}) (ι : PadicAlgCl ℓ →+* ℂ) :
    PurePerverseFactors ℓ X ι (hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0)
      0 D.total := by
  obtain ⟨M, _, _, _, d, _, f, _, r, h⟩ := hD
  exact IsGradedSubobject.pureFactors_of_proper hs f r h (smoothPurity k ℓ ι M d).2.1

/-- The comparison holds for any two arithmetic realizations of the
specified stable gradings. -/
theorem StableComparison.graded (h : StableComparison D E) {K L : ℤ → Heart ℓ X.left}
    (hK : D.Stable K) (hL : E.Stable L) : GradedComparison K L := by
  obtain ⟨B, B', hB, hB', h⟩ := h
  intro n
  obtain ⟨S, hb, hb'⟩ := h n
  obtain ⟨e⟩ := IsStableGrading.iso hB hK n
  obtain ⟨e'⟩ := IsStableGrading.iso hB' hL n
  exact ⟨S, hb.iso e (Iso.refl S), hb'.iso e' (Iso.refl S)⟩

/-- Transfer the trace calculation to any complexes realizing the same
stable gradings, without an arithmetic derived splitting. -/
theorem StableComparison.trace_eq (h : StableComparison D E)
    (hc : D.Stable (perverseGrading X.hom C)) (hf : E.Stable (perverseGrading X.hom F))
    (d : ℕ) (y : X.hom.fieldPoints (FiniteField.galoisExtension k d)) :
    arithmeticTrace ℓ X d y C = arithmeticTrace ℓ X d y F :=
  GradedComparison.arithmeticTrace_eq X (h.graded hc hf) d y

/-- A criterion on the total complexes alone for detecting stable comparison
by traces. The two complexes used to compute traces only have to realize the
stable perverse degrees. -/
theorem stableComparison_iff_trace_eq (ι : PadicAlgCl ℓ →+* ℂ)
    (hind : SimpleTraceIndependent ℓ X)
    (hd : ArithmeticPure ι 0 X D.total) (he : ArithmeticPure ι 0 X E.total)
    (hD : ∀ i, PureConstituents ι X (perverseGrading X.hom D.total i))
    (hE : ∀ i, PureConstituents ι X (perverseGrading X.hom E.total i))
    (hc : D.Stable (perverseGrading X.hom C)) (hf : E.Stable (perverseGrading X.hom F)) :
    StableComparison D E ↔ traceFamily ℓ X C = traceFamily ℓ X F := by
  constructor
  · intro h
    exact funext fun z => h.trace_eq hc hf z.1.val z.2
  · intro h
    exact ⟨_, _, hc, hf, common_pure_of_trace_eq ℓ X ι _ 0 C F
      (hc.subobject.pureFactors (purePerverseFactors_of_constituents hd hD))
      (hf.subobject.pureFactors (purePerverseFactors_of_constituents he hE)) hind h⟩

variable (ι : PadicAlgCl ℓ →+* ℂ) (hs : SimpleMixedPureStatement.{u})
    (hind : SimpleTraceIndependent ℓ X) (hD : D.HasSmoothModel) (hE : E.HasSmoothModel)
    (hc : D.Stable (perverseGrading X.hom C)) (hf : E.Stable (perverseGrading X.hom F))
include ι hs hind hD hE hc hf

/-- Reverse the local theorem, using pinned product presentations in all
residue degrees. The two geometric groups may be different. -/
theorem stableComparison_of_nonstandard (hn : NonstandardStatement.{b,v,i,j,y,z})
    (h : ∀ x, PinnedProductsAt.{u,r,b,v,i,j,y,z,p,q,s,t,l,m,n,o} ℓ X C F x) :
    StableComparison D E := by
  refine ⟨_, _, hc, hf, ?_⟩
  exact gradedComparison_of_nonstandard ℓ X C F hn h ι 0
    (hc.subobject.pureFactors (hD.pureFactors hs ι))
    (hf.subobject.pureFactors (hE.pureFactors hs ι)) hind

/-- An alternative using the auxiliary globalizations directly. -/
theorem stableComparison_of_globalizations
    (h : ∀ x, GlobalizationsAt.{u,r,b,v,i,j,y,z,p,q,s,t,l,m,n,o,a,w} ℓ X C F x) :
    StableComparison D E := by
  refine ⟨_, _, hc, hf, ?_⟩
  exact gradedComparison_of_globalizations ℓ X C F ι 0 h
    (hc.subobject.pureFactors (hD.pureFactors hs ι))
    (hf.subobject.pureFactors (hE.pureFactors hs ι)) hind

end Langlands.Ngo.Nonstandard
