import Langlands.Ngo.CameralComparisonCoordinates
import Langlands.Ngo.CameralPinnedPoints

/-! # The normalization of the cameral comparison in a chosen frame -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo.ToralTwist.KostantPair
open Cameral

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
  {P : RootDatum I X Y} {e : RootPairing.Equiv p.rootDatum P}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
  {ρ : EtaleRightTorsor S D} {a : D →* P.Aut} {A : ToralTwist f ρ a}
  {β : D →* p.basedRootDatumAut}
  {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
    (p.basedRootDatumAutLift.comp β))}
  {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
  {U : RelativeVector B.bundle} {T L : Over S}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
  (K : KostantPair p e A B V W U χ ε)
  (j : affinePointFunctor (regularCentralizer (adjointAction G) ε) ⟶ fixed k p.rootDatum)
  {M : GroupScheme A.base.bundle.left} (E : Evaluation A M)
  {c : T ⟶ A.base.bundle} (s : ρ.F.obj (op T))

local notation "J" => regularCentralizer (adjointAction G) ε

/-- The split formula at one chosen toral lift, in every affine presentation. -/
def MatchesAt (r : Frame A (.id ρ) c) (y : Over.mk c.left ⟶ K.centralizer.X)
    (v : Over.mk c.left ⟶ M.X) : Prop :=
  ∀ (C : Type u) [CommRing C] [Algebra k C]
    (i : (Over.map f).obj T ≅ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k C)))
    (x : toralAlgebra k (characterLattice p.torus) →ₐ[k] C),
    ((Over.mapPullbackAdj f).homEquiv T _).symm r.x ≫ (toralSpaceIso k e).hom =
      i.hom ≫ (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom x).op →
    ∃ z : affinePoints J (testAt p.rootDatum x),
      ((B.splitGroupFrame r.s).symm (K.groupElement y)).left =
        i.hom.left ≫ underlying (ε := ε) (A := testAt p.rootDatum x) z ∧
      ∀ l : characterLattice p.torus,
        E.eval r v (.ofAdd (e.weightEquiv l)) =
          Units.map i.hom.left.appTop.hom.toMonoidHom
            (Units.map (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom.toMonoidHom
              (Units.map (evaluation p.rootDatum x).toMonoidHom
                ((j.app (testAt p.rootDatum x) z).val (.ofAdd l))))

/-- Require the formula on every restriction that preserves the chosen outer frame. -/
def Agrees (c : T ⟶ A.base.bundle) (y : Over.mk c.left ⟶ K.centralizer.X)
    (v : Over.mk c.left ⟶ M.X) : Prop :=
  ∀ {L : Over S} (g : L ⟶ T) {b : L ⟶ A.base.bundle} (h : g ≫ c = b)
    (r : Frame A (.id ρ) b), r.s = ρ.F.map g.op s →
      K.MatchesAt j E r (overParameter g h ≫ y) (overParameter g h ≫ v)

variable {K j E s} {y : Over.mk c.left ⟶ K.centralizer.X} {v v' : Over.mk c.left ⟶ M.X}

theorem Agrees.restrict (h : K.Agrees j E s c y v) (i : L ⟶ T) :
    K.Agrees j E (ρ.F.map i.op s) (i ≫ c) (overParameter i rfl ≫ y)
      (overParameter i rfl ≫ v) := by
  intro R g b hb r hr
  have hs : r.s = ρ.F.map (g ≫ i).op s := by rw [op_comp, Functor.map_comp]; exact hr
  rw [← Category.assoc, ← Category.assoc]
  exact h (g ≫ i) ((Category.assoc g i c).trans hb) r hs

theorem Agrees.self (r : Frame A (.id ρ) c) (h : K.Agrees j E r.s c y v) :
    K.MatchesAt j E r y v := by
  have hs : r.s = ρ.F.map (𝟙 T).op r.s := by rw [op_id, ρ.F.map_id]; rfl
  have he := h (𝟙 T) (Category.id_comp c) r hs
  have h₀ : overParameter (𝟙 T) (Category.id_comp c) = 𝟙 (Over.mk c.left) := rfl
  rw [h₀, Category.id_comp, Category.id_comp] at he
  exact he

variable {r : Frame A (.id ρ) c}

theorem MatchesAt.eval (h : K.MatchesAt j E r y v)
    {C : Type u} [CommRing C] [Algebra k C]
    (i : (Over.map f).obj T ≅ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k C)))
    (x : toralAlgebra k (characterLattice p.torus) →ₐ[k] C)
    (hx : ((Over.mapPullbackAdj f).homEquiv T _).symm r.x ≫ (toralSpaceIso k e).hom =
      i.hom ≫ (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom x).op)
    (z : affinePoints J (testAt p.rootDatum x))
    (hz : ((B.splitGroupFrame r.s).symm (K.groupElement y)).left =
        i.hom.left ≫ underlying (ε := ε) (A := testAt p.rootDatum x) z)
    (l : characterLattice p.torus) :
    E.eval r v (.ofAdd (e.weightEquiv l)) =
      Units.map i.hom.left.appTop.hom.toMonoidHom
        (Units.map (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom.toMonoidHom
          (Units.map (evaluation p.rootDatum x).toMonoidHom
            ((j.app (testAt p.rootDatum x) z).val (.ofAdd l)))) := by
  obtain ⟨z', hz', hval⟩ := h C i x hx
  have eq : z' = z := underlying_injective (ε := ε) (testAt p.rootDatum x)
    ((cancel_epi i.hom.left).mp (hz'.symm.trans hz))
  subst z'
  exact hval l

theorem MatchesAt.unique [IsAffine T.left] (h : K.MatchesAt j E r y v)
    (h' : K.MatchesAt j E r y v') (l : X) :
    E.eval r v (.ofAdd l) = E.eval r v' (.ofAdd l) := by
  obtain ⟨m, rfl⟩ := e.weightEquiv.surjective l
  have : IsAffine ((Over.map f).obj T).left := inferInstanceAs (IsAffine T.left)
  obtain ⟨C, _, _, i, x, hx⟩ := exists_presentation
    (((Over.mapPullbackAdj f).homEquiv T _).symm r.x ≫ (toralSpaceIso k e).hom)
  obtain ⟨z, hz, hval⟩ := h C i x hx
  exact (hval m).trans (h'.eval i x hx z hz m).symm

theorem Agrees.unique [IsAffine T.left] (he : E.IsRoot)
    (h : K.Agrees j E s c y v) (h' : K.Agrees j E s c y v') : v = v' := by
  apply he.affine_ext s c
  intro L _ g r hr
  exact (h g rfl r hr).unique (h' g rfl r hr)

end Langlands.Ngo.ToralTwist.KostantPair
