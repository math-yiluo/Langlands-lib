import Langlands.Ngo.PointedMonodromy
import Langlands.Ngo.ToralRegularPointsProof
import Langlands.AlgebraicGeometry.AlgebraicSpace.GaloisChartPoint

/-! # Frames and Weyl orbits of lifts over a separably closed point

This module proves `Langlands.Ngo.PointedOrbitStatement`.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Langlands.GroupScheme

namespace Langlands.Ngo

universe u v w z

namespace PointedOrbit

set_option backward.isDefEq.respectTransparency false in
/-- A torsor under a discrete group on the big étale site has a frame over every
separably closed field point. -/
theorem nonempty_frame {S : Scheme.{u}} {D : Type v} [Group D] (ρ : EtaleRightTorsor S D)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (r : Spec (CommRingCat.of Ω) ⟶ S) :
    Nonempty (ρ.F.obj (op (Over.mk r))) := by
  obtain ⟨𝒰, h𝒰⟩ := ρ.locally_nonempty
  obtain ⟨i, z, hz⟩ := 𝒰.exists_eq (r (IsLocalRing.closedPoint Ω))
  let T : Over (Spec (CommRingCat.of Ω)) := Over.mk (pullback.snd (𝒰.f i) r)
  have : Etale (𝒰.f i) := 𝒰.map_prop i
  have : Etale T.hom := inferInstanceAs (Etale (pullback.snd (𝒰.f i) r))
  have : Nonempty T.left := by
    obtain ⟨t, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := 𝒰.f i) (g := r) z
      (IsLocalRing.closedPoint Ω) hz
    exact ⟨t⟩
  obtain ⟨L, _, _, _, _, ⟨pt⟩⟩ :=
    Langlands.AlgebraicGeometry.AlgebraicSpace.GaloisChartPoint.exists_separable_point T
  let φ : L →ₐ[Ω] Ω := IsSepClosed.lift
  let q : Spec (CommRingCat.of Ω) ⟶ T.left :=
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ pt.left
  have hq : q ≫ pullback.snd (𝒰.f i) r = 𝟙 _ := by
    have hpt : pt.left ≫ pullback.snd (𝒰.f i) r =
        Spec.map (CommRingCat.ofHom (algebraMap Ω L)) := Over.w pt
    have hφ : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap Ω L)) = 𝟙 _ := by
      rw [← Spec.map_comp, ← Spec.map_id]
      congr 1
      ext c
      exact φ.commutes c
    simp only [q, Category.assoc, hpt, hφ]
  let g : Over.mk r ⟶ Over.mk (𝒰.f i) := Over.homMk (q ≫ pullback.fst (𝒰.f i) r) (by
    change (q ≫ pullback.fst (𝒰.f i) r) ≫ 𝒰.f i = r
    rw [Category.assoc, pullback.condition, ← Category.assoc, hq, Category.id_comp])
  exact ⟨ρ.F.map g.op (h𝒰 i).some⟩

section Points

variable {S : Scheme.{u}} {k : Type u} [CommRing k] (f : S ⟶ Spec (CommRingCat.of k))
  {Ω : Type u} [CommRing Ω] [Algebra k Ω] (r : Spec (CommRingCat.of Ω) ⟶ S)
  (hr : r ≫ f = Spec.algebraMap k Ω)

set_option backward.isDefEq.respectTransparency false in
/-- Points over `Spec Ω` of the base change along `f` of the spectrum of a `k`-algebra `B`
are the `k`-algebra maps `B → Ω`, for the structure of `k`-algebra on `Ω` given by `r ≫ f`. -/
def pointEquiv (B : Type u) [CommRing B] [Algebra k B] :
    (Over.mk r ⟶ (Over.pullback f).obj
      ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B)))) ≃ (B →ₐ[k] Ω) where
  toFun x := Spec.homEquivAlgHom ⟨x.left ≫ pullback.fst _ f, by
    have h1 : x.left ≫ pullback.snd _ f = r := Over.w x
    change (x.left ≫ pullback.fst _ f) ≫
      ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B))).hom = _
    rw [Category.assoc, pullback.condition, ← Category.assoc, h1, hr]⟩
  invFun φ := Over.homMk (pullback.lift (Spec.homEquivAlgHom.symm φ).1 r (by
      change _ ≫ Spec.algebraMap k B = _
      rw [(Spec.homEquivAlgHom.symm φ).2, hr])) (pullback.lift_snd _ _ _)
  left_inv x := by
    have h1 : x.left ≫ pullback.snd _ f = r := Over.w x
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp
    · simpa using h1.symm
  right_inv φ := by simp

/-- The point attached to `φ` has first projection `Spec φ`. -/
theorem pointEquiv_symm_left_fst (B : Type u) [CommRing B] [Algebra k B] (φ : B →ₐ[k] Ω) :
    ((pointEquiv f r hr B).symm φ).left ≫ pullback.fst _ f =
      Spec.map (CommRingCat.ofHom φ.toRingHom) := by
  exact pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Composition with the base change of `Spec g` is precomposition with `g`. -/
theorem pointEquiv_comp {B C : Type u} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
    (g : C →ₐ[k] B)
    (x : Over.mk r ⟶ (Over.pullback f).obj
      ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B)))) :
    pointEquiv f r hr C (x ≫ (Over.pullback f).map
      ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom g).op)) =
      (pointEquiv f r hr B x).comp g := by
  obtain ⟨φ, rfl⟩ := (pointEquiv f r hr B).symm.surjective x
  rw [Equiv.apply_symm_apply, ← Equiv.eq_symm_apply]
  let h := (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom g).op
  have hm : ((Over.pullback f).map h).left ≫ pullback.fst _ f = pullback.fst _ f ≫ h.left :=
    pullback.lift_fst _ _ _
  have hm' : ((Over.pullback f).map h).left ≫ pullback.snd _ f = pullback.snd _ f :=
    pullback.lift_snd _ _ _
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · have e1 : ((pointEquiv f r hr B).symm φ ≫ (Over.pullback f).map h).left ≫
        pullback.fst _ f =
          (((pointEquiv f r hr B).symm φ).left ≫ pullback.fst _ f) ≫ h.left := by
      rw [Over.comp_left, Category.assoc, hm, Category.assoc]
    have e4 : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom g.toRingHom) =
          Spec.map (CommRingCat.ofHom (φ.comp g).toRingHom) :=
      (Spec.map_comp (CommRingCat.ofHom g.toRingHom) (CommRingCat.ofHom φ.toRingHom)).symm
    exact e1.trans ((congrArg (· ≫ h.left) (pointEquiv_symm_left_fst f r hr B φ)).trans
      (e4.trans (pointEquiv_symm_left_fst f r hr C (φ.comp g)).symm))
  · have e1 : ((pointEquiv f r hr B).symm φ ≫ (Over.pullback f).map h).left ≫
        pullback.snd _ f = ((pointEquiv f r hr B).symm φ).left ≫ pullback.snd _ f := by
      rw [Over.comp_left, Category.assoc, hm']
    exact e1.trans ((Over.w ((pointEquiv f r hr B).symm φ)).trans
      (Over.w ((pointEquiv f r hr C).symm (φ.comp g))).symm)

set_option backward.isDefEq.respectTransparency false in
/-- If the point lies in the principal open of `d`, then its algebra map does not kill `d`. -/
theorem pointEquiv_apply_ne_zero [Nontrivial Ω] {B : Type u} [CommRing B] [Algebra k B]
    (x : Over.mk r ⟶ (Over.pullback f).obj
      ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B)))) (d : B)
    (h : (x.left ≫ pullback.fst _ f) ⁻¹ᵁ PrimeSpectrum.basicOpen d = ⊤) :
    pointEquiv f r hr B x d ≠ 0 := by
  obtain ⟨φ, rfl⟩ := (pointEquiv f r hr B).symm.surjective x
  rw [Equiv.apply_symm_apply]
  intro h0
  have e := pointEquiv_symm_left_fst f r hr B φ
  have h2 : Spec.map (CommRingCat.ofHom φ.toRingHom) ⁻¹ᵁ PrimeSpectrum.basicOpen d = ⊤ :=
    e ▸ h
  have h3 : PrimeSpectrum.basicOpen (φ d) =
      (⊤ : TopologicalSpace.Opens (PrimeSpectrum Ω)) := h2
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum Ω))
  have hp : p ∈ PrimeSpectrum.basicOpen (φ d) := h3 ▸ trivial
  rw [h0, PrimeSpectrum.mem_basicOpen] at hp
  exact hp (Ideal.zero_mem _)

end Points

end PointedOrbit

open PointedOrbit

attribute [local instance] finite_weylGroup

set_option backward.isDefEq.respectTransparency false in
/-- Over a separably closed field point of the regular open there are a frame and a lift,
and in each frame the Weyl labels act simply transitively on the lifts. -/
theorem pointedOrbit {k : Type u} [Field k] {X : Type u} [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] {P : RootDatum I X Y} [P.IsReduced] (b : P.Base)
    {D : Type v} [Group D] {S : Scheme.{u}} {ρ : EtaleRightTorsor S D}
    {f : S ⟶ Spec (CommRingCat.of k)} {a : D →* P.Aut} {A : ToralTwist f ρ a} (W : A.Weyl)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (r : Spec (CommRingCat.of Ω) ⟶ S)
    (c : Over.mk r ⟶ A.base.bundle) : PointedOrbitStatement b W r c := by
  intro hk hreg
  obtain ⟨s₀⟩ := nonempty_frame ρ r
  let : Algebra k Ω := (Spec.preimage (r ≫ f)).hom.toAlgebra
  have hr : r ≫ f = Spec.algebraMap k Ω := (Spec.map_preimage (r ≫ f)).symm
  let E := pointEquiv f r hr (toralAlgebra k X)
  let F := pointEquiv f r hr (toralInvariants k P)
  have hcover (x0 : Over.mk r ⟶ (Over.pullback f).obj (toralSpace k X)) :
      F (x0 ≫ (Over.pullback f).map (toralCover k P)) = (E x0).comp (toralInvariants k P).val :=
    pointEquiv_comp f r hr _ x0
  have htransport (x0 : Over.mk r ⟶ (Over.pullback f).obj (toralSpace k X))
      (w : P.weylGroup) :
      E (x0 ≫ (Over.pullback f).map (toralSpaceTransport k P w.val).asIso.hom) =
        (E x0).comp (toralAction k P w⁻¹) := by
    rw [toralSpaceTransport_hom]
    exact pointEquiv_comp f r hr _ x0
  -- In a frame, the point `c` has a regular coordinate.
  have hframe (s : ρ.F.obj (op (Over.mk r))) :
      F ((A.base.chart s).symm c) (rootDiscriminant k P) ≠ 0 := by
    apply pointEquiv_apply_ne_zero f r hr
    have h := A.regular_chart s ((A.base.chart s).symm c)
    rw [Equiv.apply_symm_apply, hreg] at h
    exact h.symm
  -- In a frame, lifts of `c` are lifts of its coordinate.
  have hlift (s : ρ.F.obj (op (Over.mk r)))
      (x0 : Over.mk r ⟶ (Over.pullback f).obj (toralSpace k X)) :
      A.space.chart s x0 ≫ A.cover = c ↔
        (E x0).comp (toralInvariants k P).val = F ((A.base.chart s).symm c) := by
    rw [A.cover_chart, ← hcover, ← Equiv.eq_symm_apply (A.base.chart s)]
    exact F.apply_eq_iff_eq.symm
  obtain ⟨⟨x1, hx1⟩, -⟩ := toralRegularPoints.{u, w, u, z, u} k I X Y P b hk Ω
    (F ((A.base.chart s₀).symm c)) (hframe s₀)
  refine ⟨⟨s₀⟩, ⟨A.space.chart s₀ (E.symm x1), ?_⟩, ?_⟩
  · rw [hlift, Equiv.apply_symm_apply, hx1]
  intro s x y hx hy
  obtain ⟨x0, rfl⟩ := (A.space.chart s).surjective x
  obtain ⟨y0, rfl⟩ := (A.space.chart s).surjective y
  obtain ⟨-, huniq⟩ := toralRegularPoints.{u, w, u, z, u} k I X Y P b hk Ω
    (F ((A.base.chart s).symm c)) (hframe s)
  obtain ⟨w, hw, hwu⟩ := huniq (E x0) (E y0) ((hlift s x0).mp hx) ((hlift s y0).mp hy)
  have key (v : P.weylGroup) :
      W.action.act (W.chart s (ConstantFinite.point (Over.mk r) v)) (A.space.chart s x0) =
        A.space.chart s y0 ↔ (E x0).comp (toralAction k P v⁻¹) = E y0 := by
    rw [W.action_chart, (A.space.chart s).apply_eq_iff_eq, ← htransport]
    exact E.apply_eq_iff_eq.symm
  refine ⟨w⁻¹, (key w⁻¹).mpr (by rw [inv_inv]; exact hw), fun v hv => ?_⟩
  rw [← inv_inv v, hwu v⁻¹ ((key v).mp hv)]

end Langlands.Ngo
