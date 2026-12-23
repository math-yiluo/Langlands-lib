import Langlands.Endoscopy.GenericIntertwining.EvenChartParameter
import Langlands.Endoscopy.GenericIntertwining.FullOrthogonalLeviParameter
import Langlands.Endoscopy.Classical.TitsEvenFullTopology

/-! # The even orthogonal parameter with its split central scalar -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight Correspondence Weil.Local Parameter Aubert.General
open ArthurNormalization LiftScalar
open EvenOrthogonal (Cuts StandardFlag)
open EvenOrthogonal.MatrixModel _root_.Langlands.Endoscopy.Classification
open _root_.Langlands.Endoscopy.ClassicalTits.Even (fullPoints fullM fullParabolic fullFrame fullLevel)
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
open scoped Langlands.Endoscopy.ClassicalTits.Even.PadicFull
open scoped Classical

universe u uP uA v w i g r o a y z q t

/-- A parameter with the prescribed pairs and splitting, together with the
actual scalar on the split central cocharacters used for the correction. -/
def EvenBlocks.ScalarParameter {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ}
    (d : F.Carrierˣ) {K : Type q} [Field K] {G : Type u} [Group G] [TopologicalSpace G]
    (U : Frame .even (m+1) K G) (L : Levi .even (m+1)) (D : Parabolic G)
    (X : Weight (m+1) → Σ n : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) n)
    {V : Type y} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ D.M V)
    (exception : Prop) : Prop :=
  ∀ [Algebra (baseExtension F).field K] (h : U.Realizes L D (baseExtension F).field)
    (P : Path (Weight (m+1))), P.P₁ = positiveWeights L →
  ∀ (pair : Weight (m+1) → Pair.{u,t} F (baseExtension F)), BlockPairs L X pair →
    (∀ β, (pair β).toFiniteRepresentation.IsContinuous) →
  ∀ (χ : AdditiveCharacter F (baseExtension F)) (C : PadicClassical.Constants.{u,t} F (baseExtension F) χ)
    (z : AlgebraicClosure F.Carrier), z ^ 2 = algebraMap F.Carrier _ d.val →
  ∀ S : PadicClassical.Splitting F (baseExtension F) χ, S.ForDiscriminant d z →
    ∃ J : PadicClassical.Parameter.{u,t} χ C.w L P,
      J.splitting = S ∧ J.pair = pair ∧ ∀ y : L.splitCenter,
        (exception → y.val (Fin.last m) = 0) →
        ∀ v, π (Frame.eval h y (-1)) v = ((J.torus y.val).toMul : ℂ) • v

/-- The standard blocks of either special or full even orthogonal Levi
model determine a parameter with the split central scalar at minus one. -/
def EvenLeviScalarStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ} {d : F.Carrierˣ}
    {K : Type q} [Field K] [CharZero K] [Algebra F.Carrier K]
    (ρ : K) (hρ : ρ ^ 2 = algebraMap F.Carrier K d.val) (cGL : FullMap.{u,uP,uA} F),
    IsFullCorrespondence F cGL →
  ∀ X : Weight (m+1) → Σ n : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) n,
  (∀ (s : StandardFlag m d) (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F))
    (η : Option (Quadratic (localWeilGroup F))) (ψ : (evenIndex (m - s.cuts.last) η).Param)
    (e : ((L.table (evenIndex (m - s.cuts.last) η).extension).group
      ((evenIndex (m - s.cuts.last) η).key ψ)).identity.toSubgroup ≃ₜ* points (m - s.cuts.last) d)
    {V : Type y} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (standardParabolic F s).M V)
    {W : s.cuts.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : s.cuts.ends, Representation ℂ (GL (Fin (s.cuts.width k)) F.Carrier) (W k))
    {U : Type z} [AddCommGroup U] [Module ℂ U]
    (σ : Representation ℂ (points (m - s.cuts.last) d) U),
    IsTemperedBlockLeviParameter F s ρ (GLNormalization.artinMap F cGL) L η ψ e X π τ σ →
      EvenBlocks.ScalarParameter.{u,y,q,t} F d (Even.frame m d ρ hρ)
        (Even.level s ρ) (standardParabolic F s) X π False) ∧
  (∀ (hf : Even.FullParabolicStatement.{u}) (s : StandardFlag m d) (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F))
    (η : Option (Quadratic (localWeilGroup F))) (ψ : (evenIndex (m - s.cuts.last) η).Param)
    (e : ((L.table (evenIndex (m - s.cuts.last) η).extension).group
      ((evenIndex (m - s.cuts.last) η).key ψ)).X ≃ₜ* fullPoints (m - s.cuts.last) d)
    {V : Type y} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (fullM s) V)
    {W : s.cuts.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : s.cuts.ends, Representation ℂ (GL (Fin (s.cuts.width k)) F.Carrier) (W k))
    {U : Type z} [AddCommGroup U] [Module ℂ U]
    (σ : Representation ℂ (fullPoints (m - s.cuts.last) d) U),
    IsTemperedFullBlockLeviParameter F s ρ (GLNormalization.artinMap F cGL) L η ψ e X π τ σ →
      EvenBlocks.ScalarParameter.{u,y,q,t} F d (fullFrame m d ρ hρ)
        (fullLevel s ρ) (fullParabolic hf F s) X π (s.wing = none ∧ s.cuts.last = m ∧ IsSquare d.val)) ∧
  (∀ (c : Cuts m) (w : {w : F.Carrier // w ^ 2 = d.val})
    {V : Type y} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (standardParabolic F (⟨c, some w⟩ : StandardFlag m d)).M V)
    {W : c.finish.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : c.finish.ends, Representation ℂ (GL (Fin (c.finish.width k)) F.Carrier) (W k)),
    IsTemperedWingLeviParameter F c w ρ (GLNormalization.artinMap F cGL) X π τ →
      EvenBlocks.ScalarParameter.{u,y,q,t} F d (Even.frame m d ρ hρ)
        (Even.level (⟨c,some w⟩ : StandardFlag m d) ρ) (standardParabolic F (⟨c,some w⟩ : StandardFlag m d)) X π False) ∧
  (∀ (hf : Even.FullParabolicStatement.{u}) (c : Cuts m) (w : {w : F.Carrier // w ^ 2 = d.val})
    {V : Type y} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (fullM (⟨c, some w⟩ : StandardFlag m d)) V)
    {W : c.finish.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : c.finish.ends, Representation ℂ (GL (Fin (c.finish.width k)) F.Carrier) (W k)),
    IsTemperedFullWingLeviParameter F c w ρ (GLNormalization.artinMap F cGL) X π τ →
      EvenBlocks.ScalarParameter.{u,y,q,t} F d (fullFrame m d ρ hρ)
        (fullLevel (⟨c,some w⟩ : StandardFlag m d) ρ) (fullParabolic hf F (⟨c,some w⟩ : StandardFlag m d)) X π False)

end Langlands.Endoscopy.GenericIntertwining
