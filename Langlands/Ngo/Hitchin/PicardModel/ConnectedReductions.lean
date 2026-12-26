import Langlands.Ngo.Hitchin.NeutralReduction
import Langlands.AlgebraicGeometry.LangWeil.SpaceFamily.FieldPoints

/-! # Picard components via connected families of reductions -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry.LangWeil.SpaceFamily (exists_lift_of_surjective)

namespace Langlands.Ngo.Hitchin
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}
  {J K : CommGroupScheme X.left} (i : J ⟶ K) {S : Over (Spec (.of k))}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

/-- One connected family of source bundles meets the reductions of every
rational fibre and realizes all such reductions up to isomorphism. -/
structure ConnectedReductions (Q : Bun X K.toGrp S) where
  D : Over (Spec (.of k))
  conn : ConnectedSpace D.left
  P : Bun X J.toGrp D
  hit : ∀ s : pt ⟶ S, ∃ t : pt ⟶ D, Nonempty (Along (CommGroupScheme.groupHom i)
    ((picardFiber X J t).obj P) ((picardFiber X K s).obj Q))
  exhaustive : ∀ (s : pt ⟶ S) (R : FppfTorsor J.toGrp),
    Along (CommGroupScheme.groupHom i) R ((picardFiber X K s).obj Q) →
      ∃ t : pt ⟶ D, Nonempty ((picardFiber X J t).obj P ≅ R)

namespace ConnectedReductions
variable {i} {Q : Bun X K.toGrp S}

private def post {P : FppfTorsor J.toGrp} {U V : FppfTorsor K.toGrp}
    (a : Along (CommGroupScheme.groupHom i) P U) (g : U ⟶ V) :
    Along (CommGroupScheme.groupHom i) P V where
  hom := a.hom ≫ g.iso.hom
  equivariant h p := by rw [← Category.assoc, a.equivariant, g.equivariant, Category.assoc]

/-- A smooth family of reductions with geometrically connected parameter
fibres suffices if every rational reduction occurs in it. -/
def of_smooth [IsAlgClosed k] [ConnectedSpace S.left]
    {D : Over (Spec (.of k))} (p : D ⟶ S) [Smooth p.left] [GeometricallyConnected p.left]
    (P : Bun X J.toGrp D)
    (a : Along ((GroupScheme.baseChange (family X D).hom).map (CommGroupScheme.groupHom i))
      P ((Bun.restrict X K.toGrp p).obj Q))
    (h : ∀ (s : pt ⟶ S) (R : FppfTorsor J.toGrp),
      Along (CommGroupScheme.groupHom i) R ((picardFiber X K s).obj Q) →
        ∃ t : pt ⟶ D, Nonempty ((picardFiber X J t).obj P ≅ R)) :
    ConnectedReductions i Q where
  D := D
  conn := GeometricallyConnected.connectedSpace p.left p.left.isOpenMap
  P := P
  exhaustive := h
  hit s := by
    obtain ⟨t, ht⟩ := exists_lift_of_surjective p.left (Ω := k) s.left
    let u : pt ⟶ D := Over.homMk t (by rw [← Over.w p, ← Category.assoc, ht, Over.w])
    have hu : u ≫ p = s := Over.OverMorphism.ext ht
    have he : parameterFiber X u ≫ (Over.pullback X.hom).map p = parameterFiber X s := by
      rw [← hu, ← parameterFiber_comp X u, ← parameterFiber_comp X (u ≫ p),
        Category.assoc, Functor.map_comp]
    let e : (picardFiber X K u).obj ((Bun.restrict X K.toGrp p).obj Q) ≅
        (picardFiber X K s).obj Q :=
      (changeGroupFunctor (baseChangeIdIso K.toGrp)).mapIso <|
        ((reindexComp K.toGrp (parameterFiber X u) ((Over.pullback X.hom).map p)).app Q) ≪≫
        eqToIso (congrArg (fun f => (reindex K.toGrp f).obj Q) he)
    exact ⟨u, ⟨post (picardFiberAlong X i u a) e.hom⟩⟩

theorem classes (A : ConnectedReductions i Q) (s : pt ⟶ S) (u : pt ⟶ A.D) :
    reductionClasses X i ((picardFiber X K s).obj Q) =
      {picardClass X J ((picardFiber X J u).obj A.P)} := by
  let := A.conn
  ext x
  constructor
  · rintro ⟨R, ⟨a⟩, rfl⟩
    obtain ⟨t, ⟨e⟩⟩ := A.exhaustive s R a
    exact (picardClass_iso X J e).symm.trans (picardClass_family X J t u A.P)
  · rintro rfl
    obtain ⟨t, ht⟩ := A.hit s
    exact ⟨_, ht, picardClass_family X J t u A.P⟩

private theorem iso_classes {U V : FppfTorsor K.toGrp} (e : U ≅ V) :
    reductionClasses X i U = reductionClasses X i V := by
  apply Set.Subset.antisymm
  · rintro _ ⟨P, ⟨a⟩, rfl⟩
    exact ⟨P, ⟨post a e.hom⟩, rfl⟩
  · rintro _ ⟨P, ⟨a⟩, rfl⟩
    exact ⟨P, ⟨post a e.inv⟩, rfl⟩

variable (lift : ∀ (T : Over (Spec (.of k))) [ConnectedSpace T.left]
  (F : Bun X K.toGrp T), Nonempty (ConnectedReductions i F))

include lift

theorem classes_eq {U V : FppfTorsor K.toGrp} (e : picardClass X K U = picardClass X K V) :
    reductionClasses X i U = reductionClasses X i V := by
  apply (picardClass_eq_iff X K U V).mp at e
  induction e with
  | rel _ _ r =>
    cases r with
    | iso g => exact iso_classes g
    | @family T _ s t F =>
      obtain ⟨A⟩ := lift T F
      obtain ⟨u, _⟩ := A.hit s
      rw [A.classes s u, A.classes t u]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

theorem singleton (U : FppfTorsor K.toGrp) :
    ∃ x, reductionClasses X i U = {x} := by
  let E := picardPointEquivalence X K
  let F : Bun X K.toGrp pt := (bunStackEquivalence X K.toGrp pt).inverse.obj (E.inverse.obj U)
  let : ConnectedSpace (pt).left := inferInstanceAs (ConnectedSpace (Spec (.of k)))
  obtain ⟨A⟩ := lift pt F
  obtain ⟨t, _⟩ := A.hit (𝟙 pt)
  have e : (picardFiber X K (𝟙 pt)).obj F ≅ U := E.counitIso.app U
  exact ⟨_, (iso_classes e).symm.trans (A.classes (𝟙 pt) t)⟩

/-- A connected and exhaustive family of reductions for every connected
test gives a bijection on Picard components without a presentation of Bun. -/
theorem bijective [IsAffineHom J.X.hom] [Smooth J.X.hom]
    [IsAffineHom K.X.hom] [Smooth K.X.hom] :
    Function.Bijective (picardComponentsMap X i) := by
  constructor
  · intro x y h
    obtain ⟨P, rfl⟩ := picardClass_surjective X J x
    obtain ⟨R, rfl⟩ := picardClass_surjective X J y
    obtain ⟨U, ⟨a⟩⟩ := Along.exists_extension twistedTorsorStatement (CommGroupScheme.groupHom i) P
    obtain ⟨V, ⟨b⟩⟩ := Along.exists_extension twistedTorsorStatement (CommGroupScheme.groupHom i) R
    rw [picardComponentsMap_class X i a, picardComponentsMap_class X i b] at h
    obtain ⟨z, hz⟩ := singleton lift V
    have hp : picardClass X J P ∈ reductionClasses X i U := ⟨P, ⟨a⟩, rfl⟩
    have hr : picardClass X J R ∈ reductionClasses X i V := ⟨R, ⟨b⟩, rfl⟩
    rw [classes_eq lift h, hz, Set.mem_singleton_iff] at hp
    rw [hz, Set.mem_singleton_iff] at hr
    exact hp.trans hr.symm
  · apply picardComponentsMap_surjective
    intro U
    obtain ⟨x, hx⟩ := singleton lift U
    have h : x ∈ reductionClasses X i U := hx.symm ▸ Set.mem_singleton x
    obtain ⟨P, ha, _⟩ := h
    exact ⟨P, ha⟩

end ConnectedReductions
end Langlands.Ngo.Hitchin
