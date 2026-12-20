import Langlands.Endoscopy.CoTempered.AubertOperatorStatement
import Langlands.Endoscopy.CoTempered.OppositeEigenvaluesStatement
import Langlands.Endoscopy.Classification.LocalIntertwining

/-! # Aubert comparison of normalized operators on an induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open CategoryTheory Langlands.Endoscopy.Classification Langlands.Endoscopy.Packet

universe g r h u v w i o a

section Restriction
variable {G : Type g} [Group G] {H : Type h} [Group H] [TopologicalSpace H]
  {V : Type r} [AddCommGroup V] [Module ℂ V] {V' : Type r} [AddCommGroup V'] [Module ℂ V']

/-- The restriction along `j` of a representation of `G`, as an object of a full
subcategory of smooth representations of `H`. -/
abbrev restrictObj (Q : ObjectProperty (SmoothRep.{0, h, r} ℂ H)) (j : H →* G)
    (ρ : Representation ℂ G V) (hs : IsSmooth (ρ.comp j)) (hq : Q (SmoothRep.of _ hs)) :
    Q.FullSubcategory :=
  ⟨SmoothRep.of (ρ.comp j) hs, hq⟩

/-- The restriction along `j` of a map of representations of `G`. -/
def restrictHom (Q : ObjectProperty (SmoothRep.{0, h, r} ℂ H)) (j : H →* G)
    {ρ : Representation ℂ G V} {ρ' : Representation ℂ G V'} (hs : IsSmooth (ρ.comp j))
    (hq : Q (SmoothRep.of _ hs)) (hs' : IsSmooth (ρ'.comp j)) (hq' : Q (SmoothRep.of _ hs'))
    (f : ρ.IntertwiningMap ρ') : restrictObj Q j ρ hs hq ⟶ restrictObj Q j ρ' hs' hq' :=
  ObjectProperty.homMk (SmoothRep.ofHom ⟨f.toLinearMap, fun x => f.isIntertwining' (j x)⟩)

end Restriction

section Piece
variable {H : Type h} [Group H] [TopologicalSpace H] {L : Type h} [Group L] [TopologicalSpace L]
  {Q : ObjectProperty (SmoothRep.{0, h, r} ℂ H)} {QL : ObjectProperty (SmoothRep.{0, h, r} ℂ L)}

/-- One piece of the comparison in AGIKMS Proposition B.3.2 and Corollary B.3.3. On the
tempered side, `Xt` and `Zt` map to the restricted tempered induction `W`, and the
tempered operator `R` restricted to `Xt` is `T` followed by the extension `E` and the map
of `Zt`. On the other side, `Xc` and `Zc` map to the restricted induction `V`, they are
identified with the images of `Xt` and `Zt` under `D` compatibly with `ι`, and the
operator `A` restricted to `Xc` is `U` followed by the map induced from `E'`. The image of
`E` under `D` is induced from `e`. The remaining fields are the hypotheses of
`NormalizedAubertStatement`. -/
structure AubertPiece (D : Q.FullSubcategory ⥤ Q.FullSubcategory)
    (I : QL.FullSubcategory ⥤ Q.FullSubcategory)
    {W V : Q.FullSubcategory} (ι : D.obj W ≅ V) (R : W ⟶ W) (A : V ⟶ V) where
  Xt : Q.FullSubcategory
  Yt : Q.FullSubcategory
  Zt : Q.FullSubcategory
  inXt : Xt ⟶ W
  inZt : Zt ⟶ W
  T : Xt ⟶ Yt
  E : Yt ⟶ Zt
  tempered : inXt ≫ R = (T ≫ E) ≫ inZt
  Xc : Q.FullSubcategory
  Zc : Q.FullSubcategory
  inXc : Xc ⟶ V
  inZc : Zc ⟶ V
  ιX : D.obj Xt ≅ Xc
  ιZ : D.obj Zt ≅ Zc
  dualX : D.map inXt ≫ ι.hom = ιX.hom ≫ inXc
  dualZ : D.map inZt ≫ ι.hom = ιZ.hom ≫ inZc
  τ : QL.FullSubcategory
  τw : QL.FullSubcategory
  μ : Zc ≅ I.obj τ
  ιY : D.obj Yt ≅ I.obj τw
  U : Xc ⟶ I.obj τw
  E' : τw ≅ τ
  e : τw ⟶ τ
  dualE : dualMap D ιY (ιZ ≪≫ μ) E = I.map e
  coTempered : inXc ≫ A = (U ≫ I.map E'.hom ≫ μ.inv) ≫ inZc
  deformation : Deformation (dualMap D ιX ιY T).hom U.hom
  T_ne : T ≠ 0
  U_ne : U ≠ 0
  E_ne : E ≠ 0
  irreducible : τ.obj.IsIrreducible
  countable : Module.rank ℂ τ.obj ≤ Cardinal.aleph0

end Piece

/-- The Aubert data for an operator `A` on a representation `ρ` of `G` and a tempered
representation `σ` of `G` with operator `R`: a group `H` mapping to `G` (the group itself,
or the identity component of an even orthogonal group), on which both restrictions are
smooth and lie in a full subcategory `Q` (for instance representations of finite
length); a faithful additive `ℂ`-linear functor `D` on `Q` standing for Aubert duality; an
additive `ℂ`-linear functor `I` from a full subcategory `QL` of smooth representations of
a Levi group `L` standing for parabolic induction; an identification `ι` of the image
under `D` of the restriction of `σ` with the restriction of `ρ`; and the linear
automorphism `B` of the carrier of `ρ` given by the image of `R`. -/
structure AubertModel {G : Type g} [Group G] {V : Type r} [AddCommGroup V] [Module ℂ V]
    {W : Type r} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (A : ρ.IntertwiningMap ρ)
    (σ : Representation ℂ G W) (R : σ.IntertwiningMap σ) where
  H : Type h
  [group : Group H]
  [topology : TopologicalSpace H]
  L : Type h
  [leviGroup : Group L]
  [leviTopology : TopologicalSpace L]
  restrict : H →* G
  Q : ObjectProperty (SmoothRep.{0, h, r} ℂ H)
  QL : ObjectProperty (SmoothRep.{0, h, r} ℂ L)
  smooth : IsSmooth (ρ.comp restrict)
  mem : Q (SmoothRep.of _ smooth)
  temperedSmooth : IsSmooth (σ.comp restrict)
  temperedMem : Q (SmoothRep.of _ temperedSmooth)
  D : Q.FullSubcategory ⥤ Q.FullSubcategory
  [additive : D.Additive]
  [linear : D.Linear ℂ]
  [faithful : D.Faithful]
  I : QL.FullSubcategory ⥤ Q.FullSubcategory
  [inductionAdditive : I.Additive]
  [inductionLinear : I.Linear ℂ]
  ι : D.obj (restrictObj Q restrict σ temperedSmooth temperedMem) ≅
    restrictObj Q restrict ρ smooth mem
  B : V ≃ₗ[ℂ] V
  transports : ∀ v, B v = SmoothRep.hom (dualMap D ι ι
    (restrictHom Q restrict temperedSmooth temperedMem temperedSmooth temperedMem R)).hom v

namespace AubertModel
attribute [instance] group topology leviGroup leviTopology additive linear faithful
  inductionAdditive inductionLinear

variable {G : Type g} [Group G] {V : Type r} [AddCommGroup V] [Module ℂ V]
  {W : Type r} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G V} {A : ρ.IntertwiningMap ρ}
  {σ : Representation ℂ G W} {R : σ.IntertwiningMap σ}

/-- The restriction of `ρ` to `H`. -/
abbrev restricted (M : AubertModel.{g, r, h} ρ A σ R) : M.Q.FullSubcategory :=
  restrictObj M.Q M.restrict ρ M.smooth M.mem

/-- The restriction of `σ` to `H`. -/
abbrev tempered (M : AubertModel.{g, r, h} ρ A σ R) : M.Q.FullSubcategory :=
  restrictObj M.Q M.restrict σ M.temperedSmooth M.temperedMem

/-- The operator `A` as an endomorphism of the restriction of `ρ`. -/
abbrev operator (M : AubertModel.{g, r, h} ρ A σ R) : M.restricted ⟶ M.restricted :=
  restrictHom M.Q M.restrict M.smooth M.mem M.smooth M.mem A

/-- The operator `R` as an endomorphism of the restriction of `σ`. -/
abbrev temperedOperator (M : AubertModel.{g, r, h} ρ A σ R) : M.tempered ⟶ M.tempered :=
  restrictHom M.Q M.restrict M.temperedSmooth M.temperedMem M.temperedSmooth M.temperedMem R

/-- Cases (1) and (2a) of AGIKMS Proposition B.3.2: one piece whose map to the
restriction of `ρ` is surjective. -/
structure Ordinary (M : AubertModel.{g, r, h} ρ A σ R) where
  piece : AubertPiece M.D M.I M.ι M.temperedOperator M.operator
  onto : Function.Surjective (SmoothRep.hom piece.inXc.hom)

/-- Case (2b) of AGIKMS Proposition B.3.2: two pieces, indexed by the support of
functions in the identity component (`false`) or the other component (`true`). The
subspaces `space b` are complementary, exchanged by `swap`, and contained in the image
of the piece `b`. The image of the target of piece `b` lies in `space (perm b)`. -/
structure Componentwise (M : AubertModel.{g, r, h} ρ A σ R) where
  piece : Bool → AubertPiece M.D M.I M.ι M.temperedOperator M.operator
  space : Bool → Submodule ℂ V
  compl : IsCompl (space false) (space true)
  swap : G
  exchange : ∀ b x, x ∈ space b → ρ swap x ∈ space (!b)
  perm : Equiv.Perm Bool
  covers : ∀ b x, x ∈ space b → ∃ y, SmoothRep.hom (piece b).inXc.hom y = x
  target : ∀ b y, SmoothRep.hom (piece b).inZc.hom y ∈ space (perm b)

end AubertModel

/-- AGIKMS Corollary B.3.3 on an induction. In cases (1) and (2a) the operator `A` is a
nonzero multiple of the image `B` of the tempered operator. In case (2b) the subspaces
form a support decomposition for `B`, with `B` sending `space b` to `space (perm b)`, and
`A` is a nonzero multiple of `B` on each of them. -/
def AubertComparisonStatement : Prop :=
  ∀ {G : Type g} [Group G] {V : Type r} [AddCommGroup V] [Module ℂ V]
    {W : Type r} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {A : ρ.IntertwiningMap ρ}
    {σ : Representation ℂ G W} {R : σ.IntertwiningMap σ} (M : AubertModel.{g, r, h} ρ A σ R),
    (M.Ordinary → ∃ c, OrdinaryProportionality A M.B c) ∧
    ∀ C : M.Componentwise, ∃ (S : SupportDecomposition ρ M.B) (c : Bool → ℂ),
      S.space = C.space ∧ S.swap = C.swap ∧ S.perm = C.perm ∧
        ComponentwiseProportionality A S c

/-- The comparison disjunction for a normalized self-intertwining operator on the actual
induction of a local packet table. -/
def LocalAubertComparisonStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) (z : p.Word) (c : p.Class)
    {U : Type _} [AddCommGroup U] [Module ℂ U] (σ : Representation ℂ (B.group x).X U)
    (Rt : σ.IntertwiningMap σ) (M : AubertModel.{_, _, h} (R.ind p c) (R.selfMap p z c) σ Rt),
    Nonempty M.Ordinary ∨ Nonempty M.Componentwise →
      (∃ c', OrdinaryProportionality (R.selfMap p z c) M.B c') ∨
      ∃ (S : SupportDecomposition (R.ind p c) M.B) (c' : Bool → ℂ),
        ComponentwiseProportionality (R.selfMap p z c) S c'

end Langlands.Endoscopy.CoTempered
