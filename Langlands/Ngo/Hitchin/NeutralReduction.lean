import Langlands.Ngo.Hitchin.NeutralAffine
import Langlands.Ngo.Hitchin.PicardPointComponents

/-! # Reductions to the neutral subgroup and components of the Picard stack -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor

namespace Langlands.Ngo.Hitchin

variable {k : Type u} [Field k] (X : Over (Spec (.of k)))
  {J K : CommGroupScheme X.left} (i : J ⟶ K) {S : Over (Spec (.of k))}

local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

/-- A finite list of surjective finite étale covers with reductions of a bundle.
When the parameter is connected the individual covers are connected.
Every reduction at a rational parameter occurs up to isomorphism of the
underlying `J`-torsor at a rational lift. -/
structure ReductionCovers (Q : Bun X K.toGrp S) where
  I : Type u
  finite : Finite I
  nonempty : Nonempty I
  D : I → Over (Spec (.of k))
  p : ∀ d, D d ⟶ S
  isFinite : ∀ d, IsFinite (p d).left
  etale : ∀ d, Etale (p d).left
  surjective : ∀ d, Surjective (p d).left
  connected : ConnectedSpace S.left → ∀ d, ConnectedSpace (D d).left
  P : ∀ d, Bun X J.toGrp (D d)
  along : ∀ d, Along ((baseChange (family X (D d)).hom).map (CommGroupScheme.groupHom i))
    (P d) ((Bun.restrict X K.toGrp (p d)).obj Q)
  exhaustive : ∀ (s : pt ⟶ S) (R : FppfTorsor J.toGrp),
    Along (CommGroupScheme.groupHom i) R ((picardFiber X K s).obj Q) →
      ∃ (d : I) (t : pt ⟶ D d), t ≫ p d = s ∧ Nonempty ((picardFiber X J t).obj (P d) ≅ R)

/-- Geometric lifting assertion for the inclusion in Ngô, Lemma 4.10.2. -/
def NeutralReductionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [IrreducibleSpace X.left] [NoetherianSpace X.left]
    (J K : CommGroupScheme X.left) [IsAffineHom K.X.hom] [Smooth K.X.hom]
    (i : J ⟶ K), NeutralInclusion i →
      ∀ (S : Over (Spec (.of k))) (Q : Bun X K.toGrp S), Nonempty (ReductionCovers X i Q)

/-- Components of reductions of a fixed torsor on the curve. -/
def reductionClasses (Q : FppfTorsor K.toGrp) : Set (picardComponents X J) :=
  {x | ∃ P : FppfTorsor J.toGrp,
    Nonempty (Along (CommGroupScheme.groupHom i) P Q) ∧ picardClass X J P = x}

private theorem reductionClasses_iso {Q R : FppfTorsor K.toGrp} (e : Q ≅ R) :
    reductionClasses X i Q = reductionClasses X i R := by
  suffices h : ∀ {Q R : FppfTorsor K.toGrp}, (Q ⟶ R) →
      reductionClasses X i Q ⊆ reductionClasses X i R from
    Set.Subset.antisymm (h e.hom) (h e.inv)
  rintro Q R f x ⟨P, ⟨a⟩, rfl⟩
  refine ⟨P, ⟨⟨a.hom ≫ f.iso.hom, ?_⟩⟩, rfl⟩
  intro W g p
  rw [← Category.assoc, a.equivariant, f.equivariant, Category.assoc]

private lemma parameterFiber_map {T : Over (Spec (.of k))} (t : pt ⟶ T) (p : T ⟶ S) :
    parameterFiber X t ≫ (Over.pullback X.hom).map p = parameterFiber X (t ≫ p) := by
  rw [← parameterFiber_comp X t, ← parameterFiber_comp X (t ≫ p),
    Category.assoc, Functor.map_comp]

variable {X i} {Q : Bun X K.toGrp S}

namespace ReductionCovers

theorem mem (A : ReductionCovers X i Q) (d : A.I) (t : pt ⟶ A.D d) :
    picardClass X J ((picardFiber X J t).obj (A.P d)) ∈
      reductionClasses X i ((picardFiber X K (t ≫ A.p d)).obj Q) := by
  have e : (picardFiber X K t).obj ((Bun.restrict X K.toGrp (A.p d)).obj Q) ≅
      (picardFiber X K (t ≫ A.p d)).obj Q :=
    (changeGroupFunctor (baseChangeIdIso K.toGrp)).mapIso <|
      ((reindexComp K.toGrp (parameterFiber X t)
        ((Over.pullback X.hom).map (A.p d))).app Q) ≪≫
      eqToIso (congrArg (fun f => (reindex K.toGrp f).obj Q) (parameterFiber_map X t (A.p d)))
  rw [← reductionClasses_iso X i e]
  exact ⟨_, ⟨picardFiberAlong X i t (A.along d)⟩, rfl⟩

theorem lift [IsAlgClosed k] (A : ReductionCovers X i Q) (d : A.I) (s : pt ⟶ S) :
    ∃ t : pt ⟶ A.D d, t ≫ A.p d = s := by
  have := A.etale d
  have := A.surjective d
  let V : Over (Spec (.of k)) := Over.mk (pullback.snd (A.p d).left s.left)
  have : LocallyOfFiniteType V.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd (A.p d).left s.left))
  obtain ⟨x, _⟩ := (pullback.snd (A.p d).left s.left).surjective (IsLocalRing.closedPoint k)
  let v := Langlands.AlgebraicGeometry.ComponentConstant.representative V (.mk x)
  let t := v.left ≫ pullback.fst (A.p d).left s.left
  have ht : t ≫ (A.p d).left = s.left := by
    have hv : v.left ≫ pullback.snd (A.p d).left s.left = 𝟙 _ := Over.w v
    dsimp only [t]
    rw [Category.assoc, pullback.condition, ← Category.assoc, hv, Category.id_comp]
  exact ⟨Over.homMk t (by rw [← Over.w (A.p d), ← Category.assoc, ht, Over.w]),
    Over.OverMorphism.ext ht⟩

variable [IsAlgClosed k] [ConnectedSpace S.left]

/-- In a connected family, choose one lift to each connected cover over any
single rational parameter. Their classes give the entire set at every parameter. -/
theorem classes_eq_range (A : ReductionCovers X i Q)
    (u : ∀ d, pt ⟶ A.D d) (s : pt ⟶ S) :
    reductionClasses X i ((picardFiber X K s).obj Q) =
      Set.range (fun d => picardClass X J ((picardFiber X J (u d)).obj (A.P d))) := by
  ext x
  constructor
  · rintro ⟨R, ⟨a⟩, rfl⟩
    obtain ⟨d, t, _, ⟨e⟩⟩ := A.exhaustive s R a
    have := A.connected inferInstance d
    exact ⟨d, (picardClass_family X J (u d) t (A.P d)).trans (picardClass_iso X J e)⟩
  · rintro ⟨d, rfl⟩
    obtain ⟨t, ht⟩ := A.lift d s
    have := A.connected inferInstance d
    dsimp only
    rw [picardClass_family X J (u d) t (A.P d), ← ht]
    exact A.mem d t

end ReductionCovers

namespace NeutralInclusion

variable [IsAlgClosed k] [LocallyOfFiniteType X.hom] [IrreducibleSpace X.left]
  [NoetherianSpace X.left] [IsAffineHom K.X.hom] [Smooth K.X.hom]
  (h : NeutralInclusion i) (hr : NeutralReductionStatement.{u})

include h hr

theorem classes_eq {U V : FppfTorsor K.toGrp}
    (e : picardClass X K U = picardClass X K V) :
    reductionClasses X i U = reductionClasses X i V := by
  apply (picardClass_eq_iff X K U V).mp at e
  induction e with
  | rel _ _ a =>
    cases a with
    | iso f => exact reductionClasses_iso X i f
    | @family S _ s t Q =>
      obtain ⟨A⟩ := hr k X J K i h S Q
      choose u _ using fun d => A.lift d s
      rw [A.classes_eq_range u s, A.classes_eq_range u t]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

theorem classes_finite_nonempty (U : FppfTorsor K.toGrp) :
    (reductionClasses X i U).Finite ∧ (reductionClasses X i U).Nonempty := by
  let E := picardPointEquivalence X K
  let Q : Bun X K.toGrp pt := (bunStackEquivalence X K.toGrp pt).inverse.obj (E.inverse.obj U)
  have e : (picardFiber X K (𝟙 pt)).obj Q ≅ U := E.counitIso.app U
  obtain ⟨A⟩ := hr k X J K i h pt Q
  choose u _ using fun d => A.lift d (𝟙 pt)
  have := A.finite
  have := A.nonempty
  have : ConnectedSpace (pt).left := inferInstanceAs (ConnectedSpace (Spec (.of k)))
  rw [← reductionClasses_iso X i e, A.classes_eq_range u (𝟙 pt)]
  exact ⟨Set.finite_range _, Set.range_nonempty _⟩

/-- Exact description of every fibre on components by reductions of a
representative torsor. -/
theorem fiber_eq (U : FppfTorsor K.toGrp) :
    (h.componentMap X) ⁻¹' {picardClass X K U} = reductionClasses X i U := by
  ext x
  change h.componentMap X x = picardClass X K U ↔ _
  constructor
  · intro hx
    obtain ⟨P, rfl⟩ := picardClass_surjective X J x
    have := h.affine
    obtain ⟨V, ⟨a⟩⟩ := Along.exists_extension twistedTorsorStatement (CommGroupScheme.groupHom i) P
    rw [h.componentMap_class X a] at hx
    rw [← h.classes_eq hr hx]
    exact ⟨P, ⟨a⟩, rfl⟩
  · rintro ⟨P, ⟨a⟩, rfl⟩
    exact h.componentMap_class X a

theorem surjective_finite_kernel :
    letI := h.affine
    letI := h.smooth
    Function.Surjective (h.componentMap X) ∧ Finite (h.componentMap X).ker := by
  have := h.affine
  have := h.smooth
  constructor
  · intro y
    obtain ⟨U, rfl⟩ := picardClass_surjective X K y
    change ((h.componentMap X) ⁻¹' {picardClass X K U}).Nonempty
    rw [h.fiber_eq hr]
    exact (h.classes_finite_nonempty hr U).2
  · change Set.Finite ((h.componentMap X) ⁻¹' {picardClass X K (trivial K.toGrp)})
    rw [h.fiber_eq hr]
    exact (h.classes_finite_nonempty hr _).1

theorem anisotropic_iff : Anisotropic X J ↔ Anisotropic X K := by
  have := h.affine
  have := h.smooth
  obtain ⟨hs, hf⟩ := h.surjective_finite_kernel hr
  exact anisotropic_iff_of_picardComponentsMap X i hs hf

end NeutralInclusion
end Langlands.Ngo.Hitchin
