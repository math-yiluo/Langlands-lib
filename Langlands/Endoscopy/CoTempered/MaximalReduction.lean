import Langlands.Endoscopy.ECR.Split
import Langlands.Endoscopy.Packet.InductionStatement
import Langlands.Endoscopy.Packet.ComponentInclusion
import Langlands.Endoscopy.Parameter.ConjugateDuality
import Langlands.Endoscopy.Parameter.WeilConstituents
import Langlands.Representation.Induction.Parabolic
import Mathlib.LinearAlgebra.TensorProduct.Map

/-! # Scalar local intertwining for a tower of parabolics

The data and the reduction of AGIKMS §6.2, with component quotients and
actual summand maps in normalized smooth inductions.
-/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet Parameter Parameter.LocalKind
open scoped TensorProduct Classical

universe u v w i g r o k n a

/-- A common catalog with irreducible block representatives over the same Weil group. -/
structure Blocks where
  C : ECR.Catalog.{u,v,w}
  E : Type u
  [fieldE : Field E]
  [topE : TopologicalSpace E]
  [ringE : IsTopologicalRing E]
  W : Type u
  [grp : Group W]
  [top : TopologicalSpace W]
  conj : ConjugationData W
  rep : ∀ b, ARep nonarchimedean W (C.dim b)
  simple : ∀ b, (matrixObject (rep b).val).IsIrreducible
  faithful : Function.Injective (fun b =>
    (⟨C.dim b, aClassOf (rep b)⟩ : Σ d, AClass nonarchimedean W d))

attribute [instance] Blocks.fieldE Blocks.topE Blocks.ringE Blocks.grp Blocks.top

/-- Classical parameter, full paired packet and smooth irreducible models. -/
structure Level (B : Blocks.{u,v,w}) where
  param : ECR.Parameter.{u,v,w,i} B.C
  co : ∀ b ∈ param.blocks, TemperedA (swapRep (B.rep b))
  G : Type g
  [grp : Group G]
  [top : TopologicalSpace G]
  [tg : IsTopologicalGroup G]
  component : G →* Multiplicative (ZMod 2)
  connected : B.C.kind param.group ≠ .evenO → component = 1
  Irr : Type a
  packet : PairedPacket.{a,i,o} Irr param.family.Full
  model : Irr → SmoothRep.{0,g,r} ℂ G
  simple : ∀ x, (model x).IsIrreducible
  even : B.C.kind param.group = .evenO → param.family.det (z param.I) = 0

attribute [instance] Level.grp Level.top Level.tg

variable {B : Blocks.{u,v,w}} {S M T : Level.{u,v,w,i,g,r,o,a} B} {t : ℕ}

/-- A subgroup with its half modulus and a smooth inducing representation. -/
structure Inducing (G : Type g) [Group G] [TopologicalSpace G] where
  P : Subgroup G
  half : Induction.SmoothCharacter ℂ P
  levi : SmoothRep.{0,g,r} ℂ P

namespace Inducing
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Inducing.{g,r} G)

abbrev Sec := Induction.SmoothFunctions A.P (twist A.half.toMonoidHom A.levi.representation)

abbrev act : Representation ℂ G A.Sec :=
  Induction.normalizedSmoothInduced A.P A.half A.levi.representation

end Inducing

/-- The parameter, induction and component maps. Indices run from the
innermost GL block outwards. The GL factors of the Levi representations
are fixed, so the inducing occurrences are indexed by `S.packet.Occ`. -/
structure Presentation (S T : Level.{u,v,w,i,g,r,o,a} B) (t : ℕ) where
  same : B.C.kind S.param.group = B.C.kind T.param.group
  parity : ∀ b, B.C.goodType S.param.group b ↔ B.C.goodType T.param.group b
  block : Fin t → B.C.Block
  co : ∀ j, TemperedA (swapRep (B.rep (block j)))
  dual : ∀ j, B.C.dualConj (block j) = block j
  selfDual : ∀ j, IsConjugateSelfDual ((B.conj.prodTrivial SL₂).prodTrivial SL₂)
    (B.rep (block j)).val
  blocks : T.param.blocks = Finset.univ.val.map block + S.param.blocks +
    Finset.univ.val.map (B.C.dualConj ∘ block)
  retain : S.param.I ↪ T.param.I
  retains : ∀ b, T.param.block (retain b) = S.param.block b
  inc : BlockInclusion retain T.param.family S.param.family
  data : InductionData.{a,a,i,i,o,o,k} S.packet T.packet
  ind : S.Irr → Inducing.{g,r} T.G
  emb : ∀ x (l : data.Summand x), (T.model (data.label x l)).representation.IntertwiningMap
    (ind x).act
  injective : ∀ x l, Function.Injective (emb x l)
  decomposition : ∀ (d : S.packet.Occ) (f : (ind (S.packet.label d)).Sec),
    ∃! v : ∀ l, T.model (data.label (S.packet.label d) l),
      ∑ l, emb (S.packet.label d) l (v l) = f
  N : Type n
  [groupN : Group N]
  s : N → T.param.family.Full
  s_one : s 1 = 0
  s_mul : ∀ u v, s (u * v) = s u + s v
  res : S.param.family.Full → N
  perm : {σ : Equiv.Perm (Fin t) // ∀ j, block (σ j) = block j} → N
  refl : Fin t → N
  s_res : ∀ b, s (res b) = inc.inclusion b
  s_perm : ∀ σ, s (perm σ) = 0
  s_good : ∀ j, B.C.goodType T.param.group (block j) →
    ∃ b, T.param.block b = block j ∧ s (refl j) = T.param.family.gen b
  s_bad : ∀ j, ¬ B.C.goodType T.param.group (block j) → s (refl j) = 0
  extension : ∀ x, N → ((ind x).levi ≃ₗ[ℂ] (ind x).levi)
  raw : ∀ x, N → ((ind x).Sec →ₗ[ℂ] (T.G → (ind x).levi))
  op : ∀ x, N →* Module.End ℂ (ind x).Sec
  apply_op : ∀ x u f g, (op x u f).1.1 g = extension x u (raw x u f g)
  equivariant : ∀ x u g f, op x u ((ind x).act g f) = (ind x).act g (op x u f)

attribute [instance] Presentation.groupN

namespace Presentation
variable (D : Presentation.{u,v,w,i,g,r,o,k,n,a} S T t)

/-- The Levi class supplying this copy of a summand. -/
abbrev source (j : D.data.Occ) := S.packet.label j.1

abbrev embed (j : D.data.Occ) := D.emb (D.source j) j.2

abbrev character (j : D.data.Occ) := T.packet.pairing (D.data.matchOcc j)

/-- The scalar equation on the image of an actual inclusion. -/
def Acts (j : D.data.Occ) (u : D.N) : Prop :=
  ∀ v, D.op (D.source j) u (D.embed j v) = D.character j (D.s u) • D.embed j v

/-- AGIKMS (LIR), with all the summand and normalizer quantifiers. -/
def ScalarLIR : Prop := ∀ (j : D.data.Occ) (u : D.N), D.Acts j u

/-- Component generation from §1.10. -/
def Generated : Prop :=
  Subgroup.closure (Set.range D.res ∪ Set.range D.perm ∪ Set.range D.refl) = ⊤

/-- Restriction of the packet pairing along the inclusion of full components. -/
def Restriction : Prop := ∀ (j : D.data.Occ) b,
  D.character j (D.inc.inclusion b) = S.packet.pairing j.1 b

/-- Precisely the nonidentity component of the full even orthogonal residual. -/
def Outer (b : S.param.family.Full) : Prop :=
  ∃ h : B.C.kind S.param.group = .evenO, S.param.family.evenDet (S.even h) b ≠ 0

/-- The residual Weyl representative is trivial except on the outer component. -/
def lift (x : S.Irr) (ε : (D.ind x).P) (b : S.param.family.Full) : (D.ind x).P :=
  if Outer (S := S) b then ε else 1

/-- The two separate factors for the residual generators. The second equality
on the Levi space is the extension identity read off from twisted endoscopy. -/
structure Residual where
  epsilon : ∀ x, (D.ind x).P
  square : ∀ x, epsilon x * epsilon x = 1
  outside : ∀ x b, Outer (S := S) b → (T.component (epsilon x : T.G)).toAdd = 1
  standard : ∀ (d : S.packet.Occ) b f g,
    let x := S.packet.label d
    D.raw x (D.res b) f g = (D.ind x).levi.representation
      (D.lift x (epsilon x) b)⁻¹ (f.1.1 g)
  extend : ∀ (d : S.packet.Occ) b v,
    let x := S.packet.label d
    D.extension x (D.res b) v = S.packet.pairing d b •
      (D.ind x).levi.representation (D.lift x (epsilon x) b) v

/-- A single GL induction containing all GL blocks, in outside-to-inside order. -/
structure Merged where
  rank : ℕ
  shape : GeneralLinear.BlockShape rank
  order : Fin t ≃ Fin shape.length
  decreasing : StrictAnti order
  size : ∀ j, shape.size (order j) = B.C.dim (D.block j)
  half : Induction.SmoothCharacter ℂ (shape.Levi B.E)
  levi : SmoothRep.{0,u,r} ℂ (shape.Levi B.E)

abbrev Merged.space {D : Presentation.{u,v,w,i,g,r,o,k,n,a} S T t} (A : D.Merged) :=
  Induction.SmoothFunctions (A.shape.parabolic B.E)
    (A.shape.inducingRepresentation A.half A.levi.representation)

set_option maxHeartbeats 900000 in
/-- Descent to the GL self-intertwiner, tensored with the inert residual factor.
The GL identity itself is a separate hypothesis. -/
structure Permutations where
  gl : D.Merged
  R : {σ : Equiv.Perm (Fin t) // ∀ j, D.block (σ j) = D.block j} → Module.End ℂ gl.space
  view : ∀ d : S.packet.Occ,
    (D.ind (S.packet.label d)).Sec →ₗ[ℂ] (T.G → gl.space ⊗[ℂ] S.model (S.packet.label d))
  faithful : ∀ d, Function.Injective (view d)
  descend : ∀ d σ f g, view d (D.op (S.packet.label d) (D.perm σ) f) g =
    TensorProduct.map (R σ) LinearMap.id (view d f g)

/-- Theorem 3.5.1 as needed just for the GL inductions in the permutation case. -/
def Permutations.Normalized {D : Presentation.{u,v,w,i,g,r,o,k,n,a} S T t}
    (A : D.Permutations) : Prop := ∀ σ, A.R σ = LinearMap.id

end Presentation

section Stages
variable (D : Presentation.{u,v,w,i,g,r,o,k,n,a} S T (t+1))
  (I : Presentation.{u,v,w,i,g,r,o,k,n,a} S M t)
  (O : Presentation.{u,v,w,i,g,r,o,k,n,a} M T 1)

/-- One path through the intermediate packet over a fixed final occurrence. -/
structure Path (j : D.data.Occ) where
  inner : I.data.Summand (D.source j)
  outer : O.data.Summand (M.packet.label (I.data.matchOcc ⟨j.1, inner⟩))
  endpoint : O.data.matchOcc ⟨I.data.matchOcc ⟨j.1, inner⟩, outer⟩ = D.data.matchOcc j

namespace Path
variable {D I O} {j : D.data.Occ} (p : Path D I O j)

abbrev first : I.data.Occ := ⟨j.1, p.inner⟩

abbrev second : O.data.Occ := ⟨I.data.matchOcc p.first, p.outer⟩

end Path

set_option maxHeartbeats 900000 in
/-- The inclusion of the chosen intermediate induction. In the staged model
its values arise by tensoring the inner summand inclusion with an identity. -/
structure Through (U : Type r) [AddCommGroup U] [Module ℂ U]
    (view : ∀ d : S.packet.Occ, (D.ind (S.packet.label d)).Sec →ₗ[ℂ]
      (T.G → U ⊗[ℂ] (I.ind (S.packet.label d)).Sec)) (j : D.data.Occ) where
  path : Path D I O j
  value : (O.ind (O.source path.second)).levi ≃ₗ[ℂ] U ⊗[ℂ] M.model (I.data.label (D.source j) path.inner)
  incl : (O.ind (O.source path.second)).act.IntertwiningMap (D.ind (D.source j)).act
  injective : Function.Injective incl
  values : ∀ f g, view j.1 (incl f) g =
    TensorProduct.map LinearMap.id (I.embed path.first).toLinearMap (value (f.1.1 g))
  factors : ∀ v, ∃ w, D.embed j v = incl (O.embed path.second w)
  last : ∀ f, D.op (D.source j) (D.refl (Fin.last t)) (incl f) =
    incl (O.op (O.source path.second) (O.refl 0) f)

set_option maxHeartbeats 900000 in
/-- Transitivity for the outermost GL block and the two reflection descents. -/
structure Stages where
  keep : ∀ i, I.block i = D.block i.castSucc
  last : O.block 0 = D.block (Fin.last t)
  gl : SmoothRep.{0,u,r} ℂ (GeneralLinear (B.C.dim (O.block 0)) B.E)
  view : ∀ d : S.packet.Occ, (D.ind (S.packet.label d)).Sec →ₗ[ℂ]
    (T.G → gl ⊗[ℂ] (I.ind (S.packet.label d)).Sec)
  faithful : ∀ d, Function.Injective (view d)
  descend : ∀ d (i : Fin t) f g,
    view d (D.op (S.packet.label d) (D.refl i.castSucc) f) g =
      TensorProduct.map LinearMap.id (I.op (S.packet.label d) (I.refl i)) (view d f g)
  through : ∀ j, Through D I O gl view j
  restrict : O.Restriction

end Stages

/-- A tower records the inputs for each successive cut. No scalar relation
is part of the tower. The zero-block case has only the residual generators. -/
inductive Tower : {S T : Level.{u,v,w,i,g,r,o,a} B} → {t : ℕ} →
    Presentation.{u,v,w,i,g,r,o,k,n,a} S T t →
      Type (max (u+1) (v+1) (w+1) (i+1) (g+1) (r+1) (o+1) (k+1) (n+1) (a+1)) where
  | empty {S T : Level.{u,v,w,i,g,r,o,a} B} (D : Presentation S T 0)
      (gen : D.Generated) (res : D.Residual)
      (rest : D.Restriction) (trivial : ∀ σ, D.perm σ = 1) : Tower D
  | single {S T : Level.{u,v,w,i,g,r,o,a} B} (D : Presentation S T 1) : Tower D
  | more {S M T : Level.{u,v,w,i,g,r,o,a} B} {t : ℕ}
      (D : Presentation S T (t+2)) (I : Presentation S M (t+1))
      (O : Presentation M T 1) (gen : D.Generated) (res : D.Residual) (rest : D.Restriction)
      (perms : D.Permutations) (stages : Stages D I O) (inner : Tower I) : Tower D

namespace Tower

/-- Only the GL permutation operators at the merged GL levels. -/
def GLNormalization {S T : Level.{u,v,w,i,g,r,o,a} B} {t : ℕ}
    {D : Presentation.{u,v,w,i,g,r,o,k,n,a} S T t} : Tower D → Prop :=
  Tower.rec (motive := fun _ _ => Prop) (fun _ _ _ _ _ => True) (fun _ => True)
    (fun _ _ _ _ _ _ perms _ _ ih => perms.Normalized ∧ ih)

/-- Only the one-block scalar equations occurring along this tower. -/
def MaximalLIR {S T : Level.{u,v,w,i,g,r,o,a} B} {t : ℕ}
    {D : Presentation.{u,v,w,i,g,r,o,k,n,a} S T t} : Tower D → Prop :=
  Tower.rec (motive := fun _ _ => Prop) (fun _ _ _ _ _ => True) (fun A => A.ScalarLIR)
    (fun _ _ O _ _ _ _ _ _ ih => O.ScalarLIR ∧ ih)

end Tower

/-- Conditional reduction of (LIR) to one GL block, AGIKMS Lemma 6.2.1. -/
def MaximalReductionStatement : Prop :=
  ∀ {B : Blocks.{u,v,w}} {S T : Level.{u,v,w,i,g,r,o,a} B} {t : ℕ}
    (D : Presentation.{u,v,w,i,g,r,o,k,n,a} S T t) (A : Tower D),
    A.GLNormalization → A.MaximalLIR → D.ScalarLIR

end Langlands.Endoscopy.CoTempered
