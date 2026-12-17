import Langlands.GroupScheme.Loop.Framed
import Langlands.GroupScheme.Descent.DisjointTorsors

/-! # The Grassmannian of a product of coefficient algebras -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Langlands.GroupScheme.Loop

variable {k : CommRingCat.{u}} {G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
  {I : Type u} {B : CommAlgCat.{u} k} {C : I → CommAlgCat.{u} k} (π : ∀ i, B ⟶ C i)

namespace GrassmannianProduct

/-- The comparison between the restricted disc group and the disc group of a factor. -/
abbrev comparison (i : I) :
    (baseChange (discSpecMap (π i)).left).obj (discGroup G B) ≅ discGroup G (C i) :=
  Descent.pullbackComparison (discSpec B).hom (discSpecMap (π i)).left (discSpec (C i)).hom
    (Over.w (discSpecMap (π i))) G

/-- The comparison of punctured discs: the punctured discs of the factors map to the
punctured disc of `B`. -/
abbrev puncturedDesc : (∐ fun i => (puncturedSpec (C i)).left) ⟶ (puncturedSpec B).left :=
  Sigma.desc fun i => (puncturedSpecMap (π i)).left

variable [IsIso (Sigma.desc fun i => (discSpecMap (π i)).left)]
  [IsIso (puncturedDesc π)]

variable (z : ∀ i, Framed G (C i))

/-- The torsors of the factors, as torsors under the restricted disc group. -/
abbrev factorTorsor (i : I) :
    FppfTorsor ((baseChange (discSpecMap (π i)).left).obj (discGroup G B)) :=
  (z i).P.changeGroup (comparison π i).symm

/-- The torsor on the disc of `B` assembled from the torsors of the factors. -/
abbrev assembledTorsor : FppfTorsor (discGroup G B) :=
  Descent.DisjointTorsors.assemble (fun i => (discSpecMap (π i)).left) (factorTorsor π z)

/-- The frame of a factor, as a section of the factor torsor. -/
abbrev factorFrame (i : I) : Over.mk (puncture (C i)).left ⟶ (factorTorsor π z i).X :=
  (z i).frame

/-- The underlying morphism of the assembled frame. -/
def frameLeft : (puncturedSpec B).left ⟶ (assembledTorsor π z).X.left :=
  inv (puncturedDesc π) ≫ Limits.Sigma.map fun i => (factorFrame π z i).left

omit [IsIso (Sigma.desc fun i => (discSpecMap (π i)).left)] [IsIso (puncturedDesc π)] in
theorem ι_puncturedDesc (i : I) :
    Sigma.ι (fun j => (puncturedSpec (C j)).left) i ≫ puncturedDesc π =
      (puncturedSpecMap (π i)).left :=
  Sigma.ι_comp_desc (fun j => (puncturedSpecMap (π j)).left) i

theorem ι_frameLeft (i : I) :
    (puncturedSpecMap (π i)).left ≫ frameLeft π z =
      (factorFrame π z i).left ≫ Sigma.ι (fun j => (factorTorsor π z j).X.left) i := by
  rw [← ι_puncturedDesc, Category.assoc]
  unfold frameLeft
  erw [IsIso.hom_inv_id_assoc]
  exact Sigma.ι_map _ i

omit [IsIso (puncturedDesc π)] in
theorem ι_assembled_hom (i : I) :
    Sigma.ι (fun j => (factorTorsor π z j).X.left) i ≫ (assembledTorsor π z).X.hom =
      (factorTorsor π z i).X.hom ≫ (discSpecMap (π i)).left :=
  Sigma.ι_comp_desc (fun j => (factorTorsor π z j).X.hom ≫ (discSpecMap (π j)).left) i

theorem frameLeft_hom : frameLeft π z ≫ (assembledTorsor π z).X.hom = (puncture B).left := by
  rw [← cancel_epi (puncturedDesc π)]
  refine Sigma.hom_ext _ _ fun i => ?_
  rw [reassoc_of% ι_puncturedDesc, reassoc_of% ι_puncturedDesc, ← Category.assoc, ι_frameLeft]
  erw [Category.assoc, ι_assembled_hom, ← Category.assoc, Over.w (factorFrame π z i)]
  exact puncture_naturality (π i)

/-- The frame on the punctured disc of `B` assembled from the frames of the factors. -/
def assembledFrame : Over.mk (puncture B).left ⟶ (assembledTorsor π z).X :=
  Over.homMk (frameLeft π z) (frameLeft_hom π z)

/-- The framed torsor on the disc of `B` assembled from framed torsors on the factors. -/
def assembled : Framed G B where
  P := assembledTorsor π z
  frame := assembledFrame π z

/-- The restriction of the assembled framed torsor to a factor is that factor's torsor. -/
def factorHom (i : I) : FppfTorsor.Hom ((assembled π z).map (π i)).P (z i).P :=
  let h₁ : ((assembled π z).map (π i)).P ⟶ (factorTorsor π z i).changeGroup (comparison π i) :=
    (Descent.DisjointTorsors.componentHom (fun j => (discSpecMap (π j)).left)
      (factorTorsor π z) i).changeGroup (comparison π i)
  let h₂ : (factorTorsor π z i).changeGroup (comparison π i) ⟶ (z i).P :=
    (z i).P.changeGroupCancel (comparison π i).symm
  h₁ ≫ h₂

theorem map_assembled_rel (i : I) : ((assembled π z).map (π i)).Rel (z i) := by
  refine ⟨factorHom π z i, ?_⟩
  apply Over.OverMorphism.ext
  have hp := Descent.DisjointTorsors.component_isPullback (fun j => (discSpecMap (π j)).left)
    (factorTorsor π z) i
  change ((assembled π z).map (π i)).frame.left ≫ (hp.isoPullback.inv ≫ 𝟙 _) =
    (factorFrame π z i).left
  erw [Category.comp_id]
  apply hp.hom_ext
  · erw [Category.assoc, IsPullback.isoPullback_inv_fst]
    erw [Framed.map_frame_fst]
    exact ι_frameLeft π z i
  · erw [Category.assoc, IsPullback.isoPullback_inv_snd]
    exact (Over.w ((assembled π z).map (π i)).frame).trans (Over.w (factorFrame π z i)).symm

variable {π} in
/-- Framed torsors over `B` that become isomorphic over every factor are isomorphic. -/
theorem rel_of_map_rel {x y : Framed G B} (h : ∀ i, (x.map (π i)).Rel (y.map (π i))) :
    x.Rel y := by
  choose a ha using h
  let b : ∀ i, FppfTorsor.Hom (x.P.pullback (discSpecMap (π i)).left)
      (y.P.pullback (discSpecMap (π i)).left) := fun i =>
    let h₁ : x.P.pullback (discSpecMap (π i)).left ⟶
        ((x.P.pullback (discSpecMap (π i)).left).changeGroup (comparison π i)).changeGroup
          (comparison π i).symm :=
      ((x.P.pullback (discSpecMap (π i)).left).changeGroupCancel (comparison π i)).symm
    let h₂ : ((x.P.pullback (discSpecMap (π i)).left).changeGroup (comparison π i)).changeGroup
          (comparison π i).symm ⟶
        ((y.P.pullback (discSpecMap (π i)).left).changeGroup (comparison π i)).changeGroup
          (comparison π i).symm :=
      (a i).changeGroup (comparison π i).symm
    let h₃ : ((y.P.pullback (discSpecMap (π i)).left).changeGroup (comparison π i)).changeGroup
          (comparison π i).symm ⟶ y.P.pullback (discSpecMap (π i)).left :=
      (y.P.pullback (discSpecMap (π i)).left).changeGroupCancel (comparison π i)
    h₁ ≫ h₂ ≫ h₃
  have hb : ∀ i, (b i).iso.hom = (a i).iso.hom := fun i =>
    (Category.id_comp _).trans (Category.comp_id _)
  let e := Descent.DisjointTorsors.assembleHom (fun j => (discSpecMap (π j)).left) b
  refine ⟨e, ?_⟩
  apply Over.OverMorphism.ext
  change x.frame.left ≫ e.iso.hom.left = y.frame.left
  rw [← cancel_epi (puncturedDesc π)]
  refine Sigma.hom_ext _ _ fun i => ?_
  rw [reassoc_of% ι_puncturedDesc, reassoc_of% ι_puncturedDesc]
  have hm : ((Over.pullback (discSpecMap (π i)).left).map e.iso.hom).left ≫
      pullback.fst y.P.X.hom (discSpecMap (π i)).left =
      pullback.fst x.P.X.hom (discSpecMap (π i)).left ≫ e.iso.hom.left :=
    pullback.lift_fst _ _ _
  have he : (Over.pullback (discSpecMap (π i)).left).map e.iso.hom = (a i).iso.hom :=
    (Descent.DisjointTorsors.map_assembleHom _ b i).trans (hb i)
  have hai : (x.map (π i)).frame.left ≫ (a i).iso.hom.left = (y.map (π i)).frame.left :=
    congrArg (fun w => w.left) (ha i)
  have hl : ((Over.pullback (discSpecMap (π i)).left).map e.iso.hom).left = (a i).iso.hom.left :=
    congrArg (fun w => w.left) he
  refine (Framed.map_frame_fst_assoc (π i) x e.iso.hom.left).symm.trans ?_
  refine (congrArg (fun z => (x.map (π i)).frame.left ≫ z) hm.symm).trans ?_
  refine (congrArg (fun z => (x.map (π i)).frame.left ≫ z ≫
    pullback.fst y.P.X.hom (discSpecMap (π i)).left) hl).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun z => z ≫ pullback.fst y.P.X.hom (discSpecMap (π i)).left) hai).trans ?_
  exact Framed.map_frame_fst (π i) y

variable {π} in
/-- The Grassmannian of `B` is the product of the Grassmannians of the factors. -/
theorem bijective_mapGrassmannian :
    Function.Bijective fun (w : Grassmannian G B) i => mapGrassmannian G (π i) w := by
  constructor
  · intro w₁ w₂ h
    induction w₁ using Quotient.inductionOn
    induction w₂ using Quotient.inductionOn
    exact Quotient.sound (rel_of_map_rel fun i => Quotient.exact (congrFun h i))
  · intro w
    refine ⟨⟦assembled π fun i => (w i).out⟧, funext fun i => ?_⟩
    change ⟦(assembled π fun i => (w i).out).map (π i)⟧ = w i
    rw [Quotient.sound (map_assembled_rel π (fun i => (w i).out) i), Quotient.out_eq]

end GrassmannianProduct

section FiniteProduct

/-- `Spec` turns a finite product decomposition of a ring into a coproduct decomposition. -/
theorem isIso_sigmaDesc_specMap {R : CommRingCat.{u}} {J : Type u} [Finite J]
    {S : J → CommRingCat.{u}} (f : ∀ j, R ⟶ S j)
    (hf : Function.Bijective (RingHom.pi fun j => (f j).hom)) :
    IsIso (Sigma.desc fun j => Spec.map (f j)) := by
  have : IsIso (Spec.map (CommRingCat.ofHom (RingHom.pi fun j => (f j).hom))) :=
    isIso_SpecMap_iff.mpr hf
  have h : (Sigma.desc fun j => Spec.map (f j)) =
      sigmaSpec S ≫ Spec.map (CommRingCat.ofHom (RingHom.pi fun j => (f j).hom)) := by
    refine Sigma.hom_ext _ _ fun j => ?_
    rw [Sigma.ι_comp_desc, ι_sigmaSpec_assoc, ← Spec.map_comp]
    rfl
  rw [h]
  infer_instance

variable {π}

/-- Power series with coefficients in a finite product are the product of the power series
rings of the factors. -/
theorem discMap_pi_bijective
    (h : Function.Bijective (RingHom.pi fun i => (π i).hom.toRingHom)) :
    Function.Bijective (RingHom.pi fun i => (discMap (π i)).toRingHom) := by
  let e := Equiv.ofBijective _ h
  constructor
  · intro x y hxy
    refine PowerSeries.ext fun n => h.1 (funext fun i => ?_)
    exact congrArg (PowerSeries.coeff n) (congrFun hxy i)
  · intro y
    refine ⟨PowerSeries.mk fun n => e.symm fun i => PowerSeries.coeff n (y i),
      funext fun i => PowerSeries.ext fun n => ?_⟩
    change (π i).hom (PowerSeries.coeff n (PowerSeries.mk _)) = _
    rw [PowerSeries.coeff_mk]
    exact congrFun (e.apply_symm_apply fun i => PowerSeries.coeff n (y i)) i

/-- Laurent series with coefficients in a finite product are the product of the Laurent series
rings of the factors. -/
theorem puncturedMap_pi_bijective [Finite I]
    (h : Function.Bijective (RingHom.pi fun i => (π i).hom.toRingHom)) :
    Function.Bijective (RingHom.pi fun i => (puncturedMap (π i)).toRingHom) := by
  classical
  let _ := Fintype.ofFinite I
  let e := Equiv.ofBijective _ h
  constructor
  · intro x y hxy
    ext n
    refine h.1 (funext fun i => ?_)
    exact congrArg (fun z : LaurentSeries (C i) => z.coeff n) (congrFun hxy i)
  · intro y
    let c : ℤ → B := fun n => e.symm fun i => (y i).coeff n
    have hc : Function.support c ⊆ ⋃ i ∈ (Finset.univ : Finset I), (y i).support := by
      intro n hn
      by_contra hn'
      simp only [Set.mem_iUnion, Finset.mem_univ, HahnSeries.mem_support, exists_true_left,
        not_exists, not_not] at hn'
      apply hn
      change e.symm _ = 0
      rw [show (fun i => (y i).coeff n) = 0 from funext hn']
      exact e.symm_apply_eq.mpr (map_zero (RingHom.pi fun i => (π i).hom.toRingHom)).symm
    let x : LaurentSeries B :=
      ⟨c, ((Finset.isPWO_bUnion Finset.univ).2 fun i _ => (y i).isPWO_support).mono hc⟩
    refine ⟨x, funext fun i => ?_⟩
    ext n
    exact congrFun (e.apply_symm_apply fun i => (y i).coeff n) i

variable [Finite I]

theorem isIso_discDesc (h : Function.Bijective (RingHom.pi fun i => (π i).hom.toRingHom)) :
    IsIso (Sigma.desc fun i => (discSpecMap (π i)).left) :=
  isIso_sigmaDesc_specMap (R := CommRingCat.of (PowerSeries B))
    (S := fun i => CommRingCat.of (PowerSeries (C i)))
    (fun i => CommRingCat.ofHom (discMap (π i)).toRingHom) (discMap_pi_bijective h)

theorem isIso_puncturedDesc (h : Function.Bijective (RingHom.pi fun i => (π i).hom.toRingHom)) :
    IsIso (GrassmannianProduct.puncturedDesc π) :=
  isIso_sigmaDesc_specMap (R := CommRingCat.of (LaurentSeries B))
    (S := fun i => CommRingCat.of (LaurentSeries (C i)))
    (fun i => CommRingCat.ofHom (puncturedMap (π i)).toRingHom) (puncturedMap_pi_bijective h)

/-- For a finite product decomposition `B ≅ ∏ C i`, the Grassmannian of `B` is the product of
the Grassmannians of the factors. -/
theorem bijective_mapGrassmannian_of_bijective
    (h : Function.Bijective (RingHom.pi fun i => (π i).hom.toRingHom)) :
    Function.Bijective fun (w : Grassmannian G B) i => mapGrassmannian G (π i) w :=
  haveI := isIso_discDesc h
  haveI := isIso_puncturedDesc h
  GrassmannianProduct.bijective_mapGrassmannian

end FiniteProduct

end Langlands.GroupScheme.Loop
