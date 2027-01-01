import Langlands.Endoscopy.CoTempered.ArthurPermutations
import Langlands.Endoscopy.CoTempered.ArthurLeviOrbit

/-! # Calibrated Levi comparisons on selected packet charts -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open GenericIntertwining Langlands.Endoscopy.Classification Parameter UntwistedGL
open scoped TensorProduct
universe u v w i g r o k n m a z d f l h s t y

set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false

/-- The analytic and scalar part of the comparison is independent of the quotient map. -/
structure ArthurSection.MultiplierTest
    {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {D : Parabolic G} {w : Lift D D}
    {H : Type h} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] {E : Parabolic H} {v : Lift E E}
    (C : ArthurSection D w.pullback) (B : ArthurSection E v.pullback) (c d : ℂ) : Prop where
  overlap : (C.region ∩ B.region).Nonempty
  factor : ∃ b : ℂ → ℂ, AnalyticOnNhd ℂ b Set.univ ∧ b 0 = 1 ∧
    ∀ z ∈ C.region ∩ B.region, c * C.factor z = b z * (d * B.factor z)

/-- Regular comparison at a product Levi, tested on radicals and compact orbits. -/
structure ArthurAction.CalibratedRestriction
    {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {H : Type h} [Group H] [TopologicalSpace H] [LocallyCompactSpace H] [NonarchimedeanGroup H]
    {U : Type u} [AddCommGroup U] [Module ℂ U] {U' : Type v} [AddCommGroup U'] [Module ℂ U']
    {W : Type t} [AddCommGroup W] [Module ℂ W] {a : Module.End ℂ U} {b : Module.End ℂ U'}
    (A : ArthurAction.{g,r,u} G a) (B : ArthurAction.{h,s,v} H b)
    {R : Type y} [Group R] [TopologicalSpace R]
    (X : LeviInsertion G H R) (e : W ⊗[ℂ] B.V ≃ₗ[ℂ] A.V) where
  [ambientT2 : T2Space G]
  [smallT2 : T2Space H]
  [count : SecondCountableTopology H]
  compact : ∀ k : B.C.K, X.j k ∈ A.C.K
  parabolic : ∀ q : B.D.P, X.j q ∈ A.D.P
  direction : ∀ q : B.D.P, A.C.direction (A.D.split.projection
    ⟨X.j q, parabolic q⟩) = B.C.direction (B.D.split.projection q)
  p : A.D.P
  rep : A.w.rep⁻¹ = p.val * X.j B.w.rep⁻¹
  orbit : X.Tests A.C B.C
  multiplier : A.C.MultiplierTest B.C A.c B.c
  levi : B.D.M →* A.D.M
  continuous : Continuous levi
  equivariant : ∀ m u v, e (u ⊗ₜ[ℂ] B.π m v) =
    A.π (levi m) (e (u ⊗ₜ[ℂ] v))
  extension : ∀ u v, A.extension (A.correction p (e (u ⊗ₜ[ℂ] v))) =
    e (u ⊗ₜ[ℂ] B.extension v)

/-- The merged block also requires a smooth correction for the modulus. -/
structure ArthurAction.CalibratedSubgroup
    {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {H : Type h} [Group H] [TopologicalSpace H] [LocallyCompactSpace H] [NonarchimedeanGroup H]
    {U : Type u} [AddCommGroup U] [Module ℂ U] {U' : Type v} [AddCommGroup U'] [Module ℂ U']
    {W : Type t} [AddCommGroup W] [Module ℂ W] {a : Module.End ℂ U} {b : Module.End ℂ U'}
    (A : ArthurAction.{g,r,u} G a) (B : ArthurAction.{h,s,v} H b)
    {R : Type y} [Group R] [TopologicalSpace R]
    (X : LeviInsertion G H R) (e : W ⊗[ℂ] B.V ≃ₗ[ℂ] A.V) where
  restriction : A.CalibratedRestriction B X e
  δ : H →* ℂˣ
  smooth : IsOpen (δ.ker : Set H)
  weight : ∀ v : B.D.N, δ (B.w.rep⁻¹ * v) = 1
  covariance : ∀ (q : B.D.P) z,
    A.correction ⟨X.j q, restriction.parabolic q⟩ (e z) =
      (δ q.val : ℂ) • e (TensorProduct.map LinearMap.id (B.correction q) z)

/-- Outer descent uses the identity on the ambient group. -/
structure ArthurAction.CalibratedOuter {G : Type g} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {U U' : Type (max g r)} [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
    {a : Module.End ℂ U} {b : Module.End ℂ U'}
    (X : ArthurAction.{g,r,max g r} G a) (Y : ArthurAction.{g,r,max g r} G b)
    (e : Y.V →ₗ[ℂ] X.V) where
  [ambientT2 : T2Space G]
  compact : X.C.K ≤ Y.C.K
  parabolic : X.D.P ≤ Y.D.P
  direction : ∀ q : X.D.P, X.C.direction (X.D.split.projection q) =
    Y.C.direction (Y.D.split.projection ⟨q, parabolic q.property⟩)
  p : X.D.P
  rep : X.w.rep⁻¹ = p.val * Y.w.rep⁻¹
  radical : Y.D.N ≤ X.D.N
  orbit : X.C.OrbitData Y.C (MonoidHom.id G) (fun n => radical n.property)
  multiplier : X.C.MultiplierTest Y.C X.c Y.c
  stable : Y.C.Stable
  extension : ∀ v, X.extension (X.correction p (e v)) = e (Y.extension v)

/-- Use the given product decomposition of the outer Levi at the inner cut. -/
def StageView.leviInsertion {G : Type g} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {J : Type u} {H : Type g} [Group J] [Group H] [TopologicalSpace J] [TopologicalSpace H]
    {P : Inducing.{g,r} G} {P₁ : Subgroup J} {P₂ : Subgroup H}
    {W₁ W₂ : Type r} [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    {σ₁ : Representation ℂ P₁ W₁} {σ₂ : Representation ℂ P₂ W₂}
    (X : StageView P σ₁ σ₂) : LeviInsertion G H J :=
  ⟨X.Q, X.L, X.U, X.parabolic.split, X.θ⟩

namespace Presentation
variable {E : Blocks.{u,v,w}} {S T : Level.{u,v,w,i,g,r,o,m} E} {t : ℕ}
    {P : Presentation.{u,v,w,i,g,r,o,k,n,m} S T t}

/-- Use the merged general linear group as the moving factor. -/
structure CalibratedMerge (A : P.ArthurModels) (J : P.Merged)
    (hc : IsClosed (J.shape.parabolic E.E : Set (GeneralLinear J.rank E.E)))
    [LocallyCompactSpace (GeneralLinear J.rank E.E)]
    [NonarchimedeanGroup (GeneralLinear J.rank E.E)] where
  w : {σ : Equiv.Perm (Fin t) // ∀ j, P.block (σ j) = P.block j} → (J.model hc).Lift
  op : ∀ σ, ParabolicModel.Operator J.levi.representation (w σ)
  regular : ∀ σ, ArthurAction.{u,r,max u r} (GeneralLinear J.rank E.E) (op σ).selfMap.toLinearMap
  product : LeviInsertion T.G (GeneralLinear J.rank E.E) S.G
  e : ∀ (c : S.packet.Occ) σ, letI := A.loc
    letI := A.nonarch
    S.model (S.packet.label c) ⊗[ℂ] (regular σ).V ≃ₗ[ℂ] (A.act (S.packet.label c) (P.perm σ)).V
  geometry : ∀ c σ, letI := A.loc
    letI := A.nonarch
    (A.act (S.packet.label c) (P.perm σ)).CalibratedSubgroup (regular σ) product (e c σ)

end Presentation

namespace Presentation

variable {E : Blocks.{u,v,w}} {S M T : Level.{u,v,w,i,g,r,o,m} E} {t : ℕ}
    {D : Presentation.{u,v,w,i,g,r,o,k,n,m} S T (t+1)}
    {I : Presentation.{u,v,w,i,g,r,o,k,n,m} S M t}
    {O : Presentation.{u,v,w,i,g,r,o,k,n,m} M T 1}
    (A : D.ArthurModels) (B : I.ArthurModels) (F : O.ArthurModels)

/-- Use the same inducing models for each inner and outer comparison. -/
structure CalibratedStage [LocallyCompactSpace T.G] [NonarchimedeanGroup T.G]
    [SecondCountableTopology T.G] [LocallyCompactSpace M.G] [NonarchimedeanGroup M.G]
    [LocallyCompactSpace (GeneralLinear (E.C.dim (O.block 0)) E.E)]
    [NonarchimedeanGroup (GeneralLinear (E.C.dim (O.block 0)) E.E)] where
  gl : SmoothRep.{0,u,r} ℂ (GeneralLinear (E.C.dim (O.block 0)) E.E)
  inner : ∀ c : S.Irr, StageView (D.ind c)
      (gl.representation.comp (⊤ : Subgroup (GeneralLinear (E.C.dim (O.block 0)) E.E)).subtype)
      (twist (I.ind c).half.toMonoidHom (I.ind c).levi.representation)
  [compact : ∀ c : S.Irr, CompactSpace (Induction.LeftQuotient (I.ind c).P)]
  coord : ∀ c : S.Irr, (inner c).Coordinates (ρ := gl) (Q := I.ind c)
  nested : ∀ c : S.Irr, (D.ind c).P ≤ (inner c).Q
  reflect : ∀ (c : S.Irr) (j : Fin t),
    let d := D.refl j.castSucc
    let b := I.refl j
    (A.act c d).CalibratedRestriction (B.act c b) (inner c).leviInsertion
      ((inner c).insertion (ρ := gl) (Q := I.ind c) (A.act c d) (B.act c b)
        ((coord c).α.trans (A.coord c d)) (B.coord c b))
  value : ∀ j : I.data.Occ,
    (O.ind (M.packet.label (I.data.matchOcc j))).levi ≃ₗ[ℂ]
      gl ⊗[ℂ] M.model (I.data.label (S.packet.label j.1) j.2)
  compatible : ∀ j : I.data.Occ,
    let c := S.packet.label j.1
    let x := M.packet.label (I.data.matchOcc j)
    (coord c).Compatible (O := O.ind x) (τ := M.model (I.data.label c j.2))
      (I.emb c j.2) (value j)
  outer : ∀ j : I.data.Occ,
    let c := S.packet.label j.1
    let x := M.packet.label (I.data.matchOcc j)
    (A.act c (D.refl (Fin.last t))).CalibratedOuter (F.act x (O.refl 0))
      (outerRead A F c x ((coord c).read (O := O.ind x) (τ := M.model (I.data.label c j.2))
        (I.emb c j.2) (value j)))

end Presentation

namespace PacketCoordinates
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {A : PacketCoordinates B} {R : D.Operators} {G : Index (Quadratic W)}
    {Y : A.Charts R G}

/-- The merged tests and row identities on the selected models. -/
def CalibratedMerges (C : Selection Y) (Z : ChartLines.{u,v,w,i,g,r,o,a,d,f,l} R G) : Prop :=
  ∀ {L M : Level.{u,v,w,i,g,r,o,max g (r+1)} A.blocks} {t : ℕ} {x : Key K}
    (p : B.Presentation x) (P : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L M (t+2))
    (X : P.ArthurModels), ChosenModel C Z x p P X →
    ∃ (J : P.Merged)
      (hc : IsClosed (J.shape.parabolic A.blocks.E : Set (GeneralLinear J.rank A.blocks.E)))
      (_ : LocallyCompactSpace (GeneralLinear J.rank A.blocks.E))
      (_ : NonarchimedeanGroup (GeneralLinear J.rank A.blocks.E))
      (H : Presentation.CalibratedMerge X J hc),
      ∀ σ, RowModel.{u,z,u,r} (H.op σ) J.shape (outsideFirst J σ.val)

variable (C : Selection Y) (Z : ChartLines.{u,v,w,i,g,r,o,a,d,f,l} R G)

/-- The inner and outer tests on cuts of selected models. -/
def CalibratedCuts : Prop :=
  ∀ {L U M : Level.{u,v,w,i,g,r,o,max g (r+1)} A.blocks} {t : ℕ} {x y : Key K}
    (p : B.Presentation x) (q : B.Presentation y) (s : B.Presentation x),
    q.residual = p.residual → s.residual = y →
    ∀ (P : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L M (t+2))
      (I : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L U (t+1))
      (O : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} U M 1)
      (J : P.ArthurModels) (H : I.ArthurModels) (F : O.ArthurModels),
      ChosenModel C Z x p P J → ChosenModel C Z y q I H → ChosenModel C Z x s O F →
      (∀ j, I.block j = P.block j.castSucc) → O.block 0 = P.block (Fin.last (t+1)) →
      letI := J.loc
      letI := J.nonarch
      letI := H.loc
      letI := H.nonarch
      ∃ (_ : SecondCountableTopology M.G)
        (_ : LocallyCompactSpace (GeneralLinear (A.blocks.C.dim (O.block 0)) A.blocks.E))
        (_ : NonarchimedeanGroup (GeneralLinear (A.blocks.C.dim (O.block 0)) A.blocks.E)),
        Nonempty (Presentation.CalibratedStage J H F)

end PacketCoordinates
open PacketCoordinates

/-- The two sets of tests provide both regular comparisons on the very same charts. -/
def ArthurSelectedOrbitsStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {A : PacketCoordinates B} {R : D.Operators} {G : Index (Quadratic W)}
    {Y : A.Charts R G} (C : Selection Y) (Z : ChartLines.{u,v,w,i,g,r,o,a,d,f,l} R G),
    CalibratedMerges.{u,v,w,i,g,r,o,a,z,d,f,l} C Z → CalibratedCuts C Z →
    ChosenRegularMerge.{u,v,w,i,g,r,o,a,z,d,f,l} C Z ∧ ChosenGeometry C Z

end Langlands.Endoscopy.CoTempered
