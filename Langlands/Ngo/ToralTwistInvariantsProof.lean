import Langlands.Ngo.ToralTwistInvariants
import Langlands.Ngo.ToralScalarExtensionProof
import Langlands.GroupScheme.HopfMorphismBaseChange
import Mathlib.AlgebraicGeometry.AffineSpace

/-! # Descent of invariant functions on the twisted Cartan -/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open CategoryTheory.CartesianMonoidalCategory
open scoped TensorProduct

namespace Langlands.Ngo

universe u v w z

namespace ToralTwist.Weyl

attribute [local instance] finite_weylGroup

variable {k : Type u} [Field k] {X : Type u} [AddCommGroup X] {I : Type w}
  {Y : Type z} [AddCommGroup Y] (P : RootDatum I X Y) [Finite I]

section Tensor

variable (R : Type u) [CommRing R] [Algebra k R]

/-- Over a field, a fixed tensor comes from a unique tensor of invariants. -/
private theorem fixedTensor (x : R ⊗[k] toralAlgebra k X)
    (hx : ∀ w, Algebra.TensorProduct.map (AlgHom.id R R) (toralAction k P w) x = x) :
    ∃! y, Algebra.TensorProduct.map (AlgHom.id R R) (toralInvariants k P).val y = x := by
  obtain ⟨⟨e, he⟩, ⟨d, hd⟩⟩ := toralScalarExtension k R X I Y P (.inl inferInstance)
  have eqv (w : P.weylGroup) (z : R ⊗[k] toralAlgebra k X) :
      e (Algebra.TensorProduct.map (AlgHom.id R R) (toralAction k P w) z) =
        toralAction R P w (e z) := by
    induction z using TensorProduct.inductionOn with
    | tmul r v =>
      rw [show r ⊗ₜ[k] v = r • ((1 : R) ⊗ₜ[k] v) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
      simp only [map_smul, Algebra.TensorProduct.map_tmul, map_one, he, toralScalarMap_action]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  have square (y : R ⊗[k] (toralInvariants k P)) :
      e (Algebra.TensorProduct.map (AlgHom.id R R) (toralInvariants k P).val y) =
        (toralInvariants R P).val (d y) := by
    induction y using TensorProduct.inductionOn with
    | tmul r v =>
      rw [show r ⊗ₜ[k] v = r • ((1 : R) ⊗ₜ[k] v) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
      simp only [map_smul, Algebra.TensorProduct.map_tmul, map_one, he, hd]
      rfl
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  let z : toralInvariants R P := ⟨e x, fun w => (eqv w x).symm.trans (congrArg e (hx w))⟩
  refine ⟨d.symm z, e.injective ?_, fun y hy => d.injective ?_⟩
  · rw [square, d.apply_symm_apply]
    rfl
  · rw [d.apply_symm_apply]
    exact Subtype.ext ((square y).symm.trans (congrArg e hy))

end Tensor

/-- Pull functions back along an isomorphism. -/
private def back {U V : Scheme.{u}} (i : U ≅ V) : Γ(V, ⊤) ≃ Γ(U, ⊤) :=
  (Scheme.Γ.mapIso i.op).commRingCatIsoToRingEquiv.toEquiv

private theorem liftThrough {U V U' V' : Type*} (e : U ≃ U') (d : V ≃ V')
    (p : U → V) (p' : U' → V') (comm : ∀ y, d (p y) = p' (e y)) (x : V)
    (h : ∃! z, p' z = d x) : ∃! y, p y = x := by
  obtain ⟨z, hz, hu⟩ := h
  refine ⟨e.symm z, d.injective ?_, fun y hy => e.injective ?_⟩
  · rwa [comm, e.apply_symm_apply]
  · rw [e.apply_symm_apply]
    exact hu _ ((comm y).symm.trans (congrArg d hy))

section Affine

open HopfMorphismBaseChange

variable (k) (R : Type u) [CommRing R] [Algebra k R]

private def coords (B : Type u) [CommRing B] [Algebra k B] :
    Γ(((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k R)))).obj
        ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B)))).left, ⊤) ≃
      R ⊗[k] B :=
  (back (tensorSpecIso k R B).symm).trans
    (Scheme.ΓSpecIso (CommRingCat.of (R ⊗[k] B))).commRingCatIsoToRingEquiv.toEquiv

set_option backward.isDefEq.respectTransparency false in
private theorem coords_map {B C : Type u} [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]
    (p : B →ₐ[k] C) (x : Γ(((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k R)))).obj
      ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B)))).left, ⊤)) :
    coords k R C (((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k R)))).map
        ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom p).op)).left.appTop x) =
      Algebra.TensorProduct.map (AlgHom.id R R) p (coords k R B x) := by
  rw [tensorSpecIso_naturality]
  let q := CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id R R) p).toRingHom
  change (Scheme.ΓSpecIso _).hom (((tensorSpecIso k R C).inv ≫
    (tensorSpecIso k R C).hom ≫ Spec.map q ≫ (tensorSpecIso k R B).inv).appTop x) = _
  rw [Iso.inv_hom_id_assoc]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality q)
    ((tensorSpecIso k R B).inv.appTop x)

end Affine

/-- The split comparison at a spectrum. The inverse on the group element comes
from the contravariance of the spectrum functor. -/
private theorem splitAffine {R : CommRingCat.{u}} (g : Spec R ⟶ Spec (CommRingCat.of k))
    (x : Γ(((Over.pullback g).obj (toralSpace k X)).left, ⊤))
    (hx : ∀ w : P.weylGroup, ((Over.pullback g).map
      (toralSpaceTransport k P w.val).asIso.hom).left.appTop x = x) :
    ∃! y, ((Over.pullback g).map (toralCover k P)).left.appTop y = x := by
  have aux (f : CommRingCat.of k ⟶ R) (hf : Spec.map f = g) : ∃! y,
      ((Over.pullback g).map (toralCover k P)).left.appTop y = x := by
    subst g
    let : Algebra k R := f.hom.toAlgebra
    refine liftThrough (coords k R (toralInvariants k P)) (coords k R (toralAlgebra k X))
      _ _ (coords_map k R (toralInvariants k P).val) x ?_
    apply fixedTensor P R
    intro w
    refine (coords_map k R (toralAction k P w) x).symm.trans ?_
    have h := hx w⁻¹
    rw [toralSpaceTransport_hom, Subgroup.coe_inv, inv_inv, toralTransport_weyl] at h
    exact congrArg (coords k R (toralAlgebra k X)) h
  exact aux (Spec.preimage g) (Spec.map_preimage g)

variable {S T : Scheme.{u}}

/-- A commutative square with vertical isomorphisms transports pullback on functions. -/
private theorem back_square {B C B' C' : Over T} (p : B ⟶ C) (p' : B' ⟶ C')
    (b : B' ≅ B) (c : C' ≅ C) (h : b.hom ≫ p = p' ≫ c.hom) (y : Γ(C.left, ⊤)) :
    back ((Over.forget T).mapIso b) (p.left.appTop y) =
      p'.left.appTop (back ((Over.forget T).mapIso c) y) :=
  congrArg (fun q => q.left.appTop y) h

/-- The split calculation also applies to the iterated pullback used by charts. -/
private theorem splitIterated {R : CommRingCat.{u}} (g : Spec R ⟶ S)
    (f : S ⟶ Spec (CommRingCat.of k))
    (x : Γ(((Over.pullback g).obj ((Over.pullback f).obj (toralSpace k X))).left, ⊤))
    (hx : ∀ w : P.weylGroup, ((Over.pullback g).map ((Over.pullback f).map
      (toralSpaceTransport k P w.val).asIso.hom)).left.appTop x = x) :
    ∃! y, ((Over.pullback g).map ((Over.pullback f).map (toralCover k P))).left.appTop y = x := by
  let e := Over.pullbackComp g f
  have comm {B C : Over (Spec (CommRingCat.of k))} (p : B ⟶ C) :=
    back_square _ _ (e.app B) (e.app C) (e.hom.naturality p).symm
  refine liftThrough _ _ _ _ (comm (toralCover k P)) x ?_
  apply splitAffine P (g ≫ f)
  intro w
  exact (comm (toralSpaceTransport k P w.val).asIso.hom x).symm.trans
    (congrArg (back ((Over.forget _).mapIso (e.app _))) (hx w))

variable {P} {D : Type v} [Group D] {ρ : EtaleRightTorsor S D}
  {f : S ⟶ Spec (CommRingCat.of k)} {a : D →* P.Aut} {A : ToralTwist f ρ a}
  (W : A.Weyl)

/-- Evaluate the equalizer equation at a pair of points via the slice adjunction. -/
private theorem evalInvariant (g : T ⟶ S) (x : W.invariants g) {U : Over T}
    (w : (Over.map g).obj U ⟶ W.group.X) (y : (Over.map g).obj U ⟶ A.space.bundle) :
    ((Over.mapPullbackAdj g).homEquiv U _ (W.action.act w y)).left.appTop x.val =
      ((Over.mapPullbackAdj g).homEquiv U _ y).left.appTop x.val := by
  have hx := x.property
  unfold invariants at hx
  rw [RingHom.mem_eqLocus] at hx
  let z := (Over.mapPullbackAdj g).homEquiv U _ (lift w y)
  have h : (z ≫ (Over.pullback g).map W.action.hom).left.appTop x.val =
      (z ≫ (Over.pullback g).map (snd W.group.X A.space.bundle)).left.appTop x.val :=
    congrArg z.left.appTop.hom hx
  dsimp only [z] at h
  rw [← Adjunction.homEquiv_naturality_right, ← Adjunction.homEquiv_naturality_right,
    lift_snd] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- In a frame the whole-group equation implies every constant Weyl equation. -/
private theorem fixedChart (g : T ⟶ S) (s : ρ.F.obj (op (Over.mk g))) (x : W.invariants g)
    (w : P.weylGroup) :
    let z := (A.space.chartIso s).hom.left.appTop x.val
    ((Over.pullback g).map ((Over.pullback f).map
      (toralSpaceTransport k P w.val).asIso.hom)).left.appTop z = z := by
  let B := (Over.pullback f).obj (toralSpace k X)
  let U := (Over.pullback g).obj B
  let e : ρ.F.obj (op ((Over.map g).obj U)) := TwistedSpace.frameOver ρ s U
  let p : B ⟶ B := (Over.pullback f).map (toralSpaceTransport k P w.val).asIso.hom
  let t := (Over.mapPullbackAdj g).homEquiv U B
  have apply_chart (z : U ⟶ U) :
      (Over.mapPullbackAdj g).homEquiv U _ (A.space.chart e (t.symm z)) =
        z ≫ (A.space.chartIso s).hom := (A.space.chartIso_apply s z).symm
  have h := W.evalInvariant g x (W.chart e (ConstantFinite.point _ w))
    (A.space.chart e (t.symm (𝟙 U)))
  rw [W.action_chart e w (t.symm (𝟙 U))] at h
  have he : t.symm (𝟙 U) ≫ p = t.symm ((Over.pullback g).map p) := by
    dsimp only [t]
    rw [← Adjunction.homEquiv_naturality_right_symm, Category.id_comp]
  change ((Over.mapPullbackAdj g).homEquiv U _
    (A.space.chart e (t.symm (𝟙 U) ≫ p))).left.appTop x.val = _ at h
  rw [he, apply_chart, apply_chart, Category.id_comp] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem framed {R : CommRingCat.{u}} (g : Spec R ⟶ S)
    (s : ρ.F.obj (op (Over.mk g))) (x : W.invariants g) :
    ∃! y, ((Over.pullback g).map A.cover).left.appTop y = x.val := by
  have sq := back_square _ _ (A.space.chartIso s) (A.base.chartIso s)
    (TwistedSpace.IsTwistOf.square s (B := A.space) (C := A.base)
      (p := (Over.pullback f).map (toralCover k P)) (q := A.cover) A.cover_chart)
  exact liftThrough _ _ _ _ sq x.val (splitIterated P g f _ (W.fixedChart g s x))

section Descent

open Limits MonoidalCategory

/-- The presheaf on the big étale site given by functions on the varying pullback. -/
private def functions (B : Over S) : (Over S)ᵒᵖ ⥤ Type u :=
  (tensorLeft B ⋙ Over.forget S).op ⋙ Scheme.Γ ⋙ forget CommRingCat

private theorem sectionsSheaf : Presieve.IsSheaf Scheme.etaleTopology.{u}
    (Scheme.Γ ⋙ forget CommRingCat) := by
  let L := Spec (CommRingCat.of (MvPolynomial PUnit.{u+1} (ULift.{u} ℤ)))
  let e : yoneda.obj L ≅ (Scheme.Γ ⋙ forget CommRingCat) :=
    NatIso.ofComponents (fun U => ((AffineSpace.toSpecMvPolyIntEquiv PUnit (X := U.unop)).trans
      (Equiv.funUnique _ _)).toIso) (by intros; rfl)
  have : Scheme.etaleTopology.{u}.Subcanonical :=
    GrothendieckTopology.Subcanonical.of_le Scheme.etaleTopology_le_proetaleTopology
  exact Presieve.isSheaf_iso _ e
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)

set_option backward.isDefEq.respectTransparency false in
private theorem functionsSheaf (B : Over S) :
    Presieve.IsSheaf (Scheme.etaleTopology.over S) (functions B) := by
  let e : Over.pullback B.hom ⋙ Over.forget B.left ≅ tensorLeft B ⋙ Over.forget S :=
    NatIso.ofComponents (fun U => pullbackSymmetry U.hom B.hom) (by
      intro U V p
      change ((Over.pullback B.hom).map p).left ≫ (pullbackSymmetry V.hom B.hom).hom =
        (pullbackSymmetry U.hom B.hom).hom ≫ (B ◁ p).left
      apply pullback.hom_ext <;> simp [Over.pullback_map_left])
  have := Functor.isContinuous_comp' e (Scheme.etaleTopology.over S)
    (Scheme.etaleTopology.over B.left) Scheme.etaleTopology
  exact (tensorLeft B ⋙ Over.forget S).op_comp_isSheaf_of_isSheaf_type _ sectionsSheaf

set_option backward.isDefEq.respectTransparency false in
/-- Pullback on functions, natural in the test scheme. -/
private def pullFunctions {B C : Over S} (p : B ⟶ C) : functions C ⟶ functions B where
  app U := ↾(((Over.pullback U.unop.hom).map p).left.appTop.hom)
  naturality := by
    intro V U i
    have sq : (B ◁ i.unop).left ≫ ((Over.pullback V.unop.hom).map p).left =
        ((Over.pullback U.unop.hom).map p).left ≫ (C ◁ i.unop).left := by
      apply pullback.hom_ext <;> simp [Over.pullback_map_left]
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (fun q => q.appTop.hom x) sq.symm

set_option backward.isDefEq.respectTransparency false in
/-- Every test has an étale cover by spectra with frames. -/
private theorem framedCover (ρ : EtaleRightTorsor S D) (U : Over S) :
    ∃ (J : Type u) (R : J → CommRingCat.{u}) (b : ∀ i, Spec (R i) ⟶ S)
      (j : ∀ i, Over.mk (b i) ⟶ U),
      Sieve.ofArrows _ j ∈ Scheme.etaleTopology.over S U ∧
      ∀ i, Nonempty (ρ.F.obj (op (Over.mk (b i)))) := by
  obtain ⟨𝒰, h𝒰⟩ := ρ.locally_nonempty
  let 𝒱 : Scheme.Cover.{u} (Scheme.precoverage @Etale) U.left := 𝒰.pullback₁ U.hom
  let 𝒲 : Scheme.Cover.{u} (Scheme.precoverage @Etale) U.left := 𝒱.bind fun i =>
    (𝒱.X i).affineOpenCover.openCover.changeProp (Q := @Etale) (fun _ => inferInstance)
  let R (i : 𝒲.I₀) := (𝒱.X i.1).affineOpenCover.X i.2
  let b (i : 𝒲.I₀) : Spec (R i) ⟶ S := 𝒲.f i ≫ U.hom
  refine ⟨𝒲.I₀, R, b, fun i => Over.homMk (𝒲.f i) rfl, ?_, fun i => ?_⟩
  · rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    exact 𝒲.mem_grothendieckTopology
  · let p : Over.mk (b i) ⟶ Over.mk (𝒰.f i.1) :=
      Over.homMk ((𝒱.X i.1).affineOpenCover.f i.2 ≫ 𝒰.pullbackHom U.hom i.1) (by
        let l := (𝒱.X i.1).affineOpenCover.f i.2
        exact (Category.assoc l _ (𝒰.f i.1)).trans
          ((congrArg (l ≫ ·) (𝒰.pullbackHom_map U.hom i.1)).trans
            (Category.assoc l (𝒱.f i.1) U.hom).symm))
    exact (h𝒰 i.1).map (ρ.F.map p.op)

/-- A natural map of sheaves that identifies the source with an equalizer on
framed affine tests does so on all tests. Only the source and middle presheaves
need descent here. -/
private theorem descend (ρ : EtaleRightTorsor S D) {F G H : (Over S)ᵒᵖ ⥤ Type u}
    (hF : Presieve.IsSheaf (Scheme.etaleTopology.over S) F)
    (hG : Presieve.IsSheaf (Scheme.etaleTopology.over S) G)
    (p : F ⟶ G) (q r : G ⟶ H)
    (hp : ∀ U y, q.app (op U) (p.app (op U) y) = r.app (op U) (p.app (op U) y))
    (ha : ∀ {R : CommRingCat.{u}} (b : Spec R ⟶ S), ρ.F.obj (op (Over.mk b)) →
      ∀ x, q.app (op (Over.mk b)) x = r.app (op (Over.mk b)) x →
        ∃! y, p.app (op (Over.mk b)) y = x)
    (U : Over S) (x : G.obj (op U)) (hx : q.app (op U) x = r.app (op U) x) :
    ∃! y, p.app (op U) y = x := by
  have inj (V : Over S) : Function.Injective (p.app (op V)) := by
    intro y z hyz
    obtain ⟨J, R, b, j, hj, hs⟩ := framedCover ρ V
    apply (hF.isSheafFor (Presieve.ofArrows _ j) hj).isSeparatedFor.ext
    rintro _ _ ⟨i⟩
    apply (ha (b i) (hs i).some _ (hp _ (F.map (j i).op z))).unique
    · rw [p.naturality_apply, p.naturality_apply, hyz]
    · rfl
  obtain ⟨J, R, b, j, hj, hs⟩ := framedCover ρ U
  have hi (i : J) : ∃ y, p.app (op (Over.mk (b i))) y = G.map (j i).op x := by
    apply (ha (b i) (hs i).some _ ?_).exists
    rw [q.naturality_apply, r.naturality_apply, hx]
  choose y hy using hi
  have compat : Presieve.Arrows.Compatible F j y := by
    intro i l V a c e
    apply inj V
    rw [p.naturality_apply, p.naturality_apply, hy, hy, ← Functor.map_comp_apply,
      ← Functor.map_comp_apply, ← op_comp, ← op_comp, e]
  obtain ⟨t, ht, _⟩ := (Presieve.isSheafFor_arrows_iff _ j).mp
    (hF.isSheafFor _ hj) y compat
  have eq : p.app (op U) t = x := by
    apply (hG.isSheafFor (Presieve.ofArrows _ j) hj).isSeparatedFor.ext
    rintro _ _ ⟨i⟩
    rw [← p.naturality_apply, ht, hy]
  exact ⟨t, eq, fun z hz => inj U (hz.trans eq.symm)⟩

end Descent

/-- The whole-group equalizer has unique preimages over every base change. -/
private theorem preimage (g : T ⟶ S) (x : W.invariants g) :
    ∃! y, ((Over.pullback g).map A.cover).left.appTop y = x.val := by
  refine descend ρ (functionsSheaf A.base.bundle) (functionsSheaf A.space.bundle)
    (pullFunctions A.cover) (pullFunctions W.action.hom)
    (pullFunctions (snd W.group.X A.space.bundle)) ?_ ?_ (Over.mk g) x.val ?_
  · intro U y
    exact W.cover_mem_invariants U.hom y
  · intro R b s t ht
    exact W.framed b s ⟨t, ht⟩
  · exact x.property

end ToralTwist.Weyl

/-- The quotient by the twisted Weyl group in the sense of invariant functions
commutes with arbitrary change of base. -/
theorem toralTwistInvariants : ToralTwistInvariantsStatement.{u,v,w,z} := by
  intro k _ X _ _ _ I _ Y _ _ _ P _ b _ S f D _ ρ a A W T g
  constructor
  · intro y z h
    exact (W.preimage g (W.quotientMap g z)).unique (congrArg Subtype.val h) rfl
  · intro x
    obtain ⟨y, hy, _⟩ := W.preimage g x
    exact ⟨y, Subtype.ext hy⟩

end Langlands.Ngo

#check Langlands.Ngo.toralTwistInvariants
#print axioms Langlands.Ngo.toralTwistInvariants
