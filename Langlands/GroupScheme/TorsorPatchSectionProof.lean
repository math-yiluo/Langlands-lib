import Langlands.GroupScheme.TorsorPatchSection

/-! # Gluing equivariant maps over a Cartier patch -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped nonZeroDivisors

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Langlands.GroupScheme.FppfTorsor
attribute [local instance] TwistBaseChange.action

namespace CartierGluing

variable {S X Y Z : Scheme.{u}}

section Rings

variable {A B C E R : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing E]
  [CommRing R]

/-- Injectivity modulo the local equation allows successive cancellation of denominators. -/
private lemma cancelPowers (j : A →+* B) (t : A) (ht : j t ∈ B⁰)
    (h : ∀ x, j t ∣ j x → t ∣ x) (n : ℕ) (x : A) (y : B)
    (e : j x = y * j t ^ n) : ∃ c, x = c * t ^ n ∧ j c = y := by
  induction n generalizing x with
  | zero => exact ⟨x, by simp, by simpa using e⟩
  | succ n ih =>
    rw [pow_succ, ← mul_assoc] at e
    obtain ⟨d, rfl⟩ := h x (e ▸ dvd_mul_left _ _)
    rw [map_mul, mul_comm (j t)] at e
    obtain ⟨c, hc, rfl⟩ := ih d ((isRegular_iff_mem_nonZeroDivisors.mpr ht).2 e)
    exact ⟨c, by rw [hc, pow_succ, mul_comm t, mul_assoc], rfl⟩

private lemma awayInj [Algebra A C] {t : A} [IsLocalization.Away t C] (ht : t ∈ A⁰) :
    Function.Injective (algebraMap A C) :=
  IsLocalization.injective C (M := .powers t) (by rintro _ ⟨n, rfl⟩; exact pow_mem ht n)

private lemma descend [Algebra A C] [Algebra B E] (j : A →+* B) (p : C →+* E)
    (t : A) [IsLocalization.Away t C] [IsLocalization.Away (j t) E]
    (ht : t ∈ A⁰) (ht' : j t ∈ B⁰) (h : ∀ x, j t ∣ j x → t ∣ x)
    (comm : ∀ x, p (algebraMap A C x) = algebraMap B E (j x))
    (a : R →+* C) (b : R →+* B) (match' : ∀ x, p (a x) = algebraMap B E (b x)) :
    ∃ f : R →+* A, (∀ x, algebraMap A C (f x) = a x) ∧ (∀ x, j (f x) = b x) := by
  have lifts (x : R) : ∃ c, algebraMap A C c = a x ∧ j c = b x := by
    obtain ⟨n, y, hy⟩ := IsLocalization.Away.surj t (a x)
    have e : j y = b x * j t ^ n := by
      apply awayInj (C := E) ht'
      rw [← comm, ← hy, map_mul, map_pow, match', comm, map_mul, map_pow]
    obtain ⟨c, rfl, hc⟩ := cancelPowers j t ht' h n y _ e
    refine ⟨c, ((IsLocalization.Away.algebraMap_isUnit (S := C) t).pow n).mul_right_cancel ?_, hc⟩
    rw [hy, map_mul, map_pow]
  choose f hf hf' using lifts
  have inj := awayInj (C := C) ht
  exact ⟨{ toFun := f
           map_one' := inj (by rw [hf, map_one, map_one])
           map_zero' := inj (by rw [hf, map_zero, map_zero])
           map_add' := fun x y => inj (by rw [hf, map_add, map_add, hf, hf])
           map_mul' := fun x y => inj (by rw [hf, map_mul, map_mul, hf, hf]) }, hf, hf'⟩

end Rings

/-- A global generator of an invertible ideal is regular. -/
private lemma regular [IsAffine X] (J : X.IdealSheafData) (hJ : J.IsInvertible)
    (t : Γ(X, ⊤)) (ht : J.ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.span {t}) :
    t ∈ Γ(X, ⊤)⁰ := by
  refine mem_nonZeroDivisors_iff_right.mpr fun x hx => ?_
  apply X.IsSheaf.section_ext fun z _ => ?_
  obtain ⟨U, hz, u, hu, he⟩ := hJ z
  have hle : U ≤ (⟨⊤, isAffineOpen_top X⟩ : X.affineOpens) := le_top (a := U.1)
  rw [← J.map_ideal hle, ht, Ideal.map_span, Set.image_singleton] at he
  let r := X.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op
  obtain ⟨d, hd⟩ : r t ∣ u :=
    Ideal.mem_span_singleton.mp (he.symm ▸ Ideal.subset_span (Set.mem_singleton u))
  refine ⟨U.1, le_top, hz, ?_⟩
  change r x = r 0
  rw [map_zero]
  apply (mem_nonZeroDivisors_iff_right.mp hu)
  rw [hd, ← mul_assoc, ← map_mul, hx, map_zero, zero_mul]

private lemma reflect [IsAffine X] (J : X.IdealSheafData)
    (t : Γ(X, ⊤)) (ht : J.ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.span {t})
    (g : Y ⟶ X) (v : J.subscheme ⟶ Y) (hv : v ≫ g = J.subschemeι)
    (x : Γ(X, ⊤)) (hx : g.appTop t ∣ g.appTop x) : t ∣ x := by
  have hk : RingHom.ker J.subschemeι.appTop.hom = Ideal.span {t} :=
    (J.ker_subschemeι_app ⟨⊤, isAffineOpen_top X⟩).trans ht
  have ht0 : J.subschemeι.appTop t = 0 :=
    RingHom.mem_ker.mp (hk.symm ▸ Ideal.subset_span (Set.mem_singleton t))
  rw [← Ideal.mem_span_singleton, ← hk, RingHom.mem_ker]
  rw [← hv, Scheme.Hom.comp_appTop] at ht0 ⊢
  obtain ⟨d, hd⟩ := hx
  change v.appTop (g.appTop x) = 0
  change v.appTop (g.appTop t) = 0 at ht0
  rw [hd, map_mul, ht0, zero_mul]

private lemma appEq {W : Scheme.{u}} {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ W}
    {d : W ⟶ Z} (e : a ≫ b = c ≫ d) (x : Γ(Z, ⊤)) :
    a.appTop (b.appTop x) = c.appTop (d.appTop x) := by
  have eq := congrArg Scheme.Hom.appTop e
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at eq
  exact ConcreteCategory.congr_hom eq x

private lemma affineExt [IsAffine X] [IsAffine Z] {t : Γ(X, ⊤)} (ht : t ∈ Γ(X, ⊤)⁰)
    {a b : X ⟶ Z} (e : (X.basicOpen t).ι ≫ a = (X.basicOpen t).ι ≫ b) : a = b := by
  apply ext_of_isAffine
  ext x
  exact awayInj (C := Γ(X.basicOpen t, ⊤)) ht (appEq e x)

private lemma realize [IsAffine Z] (f : Γ(Z, ⊤) ⟶ Γ(X, ⊤)) (i : Y ⟶ X) (a : Y ⟶ Z)
    (h : ∀ x, i.appTop (f x) = a.appTop x) :
    i ≫ X.toSpecΓ ≫ Spec.map f ≫ Z.isoSpec.inv = a := by
  have e : f ≫ i.appTop = a.appTop := by ext x; exact h x
  rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, ← Spec.map_comp_assoc,
    e, ← Scheme.toSpecΓ_naturality_assoc, Scheme.toSpecΓ_isoSpec_inv, Category.comp_id]

/-- Glue maps into an affine scheme using the ring square on two principal opens. -/
private lemma affineGlue [IsAffine X] [IsAffine Y] [IsAffine Z]
    (J : X.IdealSheafData) (hJ : J.IsInvertible)
    (t : Γ(X, ⊤)) (ht : J.ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.span {t})
    (g : Y ⟶ X) (hg : (J.comap g).IsInvertible)
    (v : J.subscheme ⟶ Y) (hv : v ≫ g = J.subschemeι)
    (a : (X.basicOpen t).toScheme ⟶ Z) (b : Y ⟶ Z)
    (p : (Y.basicOpen (g.appTop t)).toScheme ⟶ (X.basicOpen t).toScheme)
    (hp : p ≫ (X.basicOpen t).ι = (Y.basicOpen (g.appTop t)).ι ≫ g)
    (hab : p ≫ a = (Y.basicOpen (g.appTop t)).ι ≫ b) :
    ∃ f : X ⟶ Z, (X.basicOpen t).ι ≫ f = a ∧ g ≫ f = b := by
  have ht' : g.appTop t ∈ Γ(Y, ⊤)⁰ := by
    apply regular (J.comap g) hg
    rw [J.ideal_top_comap_of_isAffine, ht, Ideal.map_span, Set.image_singleton]
  obtain ⟨f, fa, fb⟩ := descend g.appTop.hom p.appTop.hom t (regular J hJ t ht) ht'
    (reflect J t ht g v hv) (appEq hp) a.appTop.hom b.appTop.hom (appEq hab)
  let F := CommRingCat.ofHom f
  exact ⟨_, realize F _ a fa, realize F g b fb⟩

private lemma charts (J : X.IdealSheafData) (hJ : J.IsInvertible) :
    ∃ 𝒰 : X.OpenCover.{u}, ∀ i, ∃ (_h : IsAffine (𝒰.X i)) (t : Γ(𝒰.X i, ⊤)),
      (J.comap (𝒰.f i)).ideal ⟨⊤, @isAffineOpen_top _ _h⟩ = Ideal.span {t} := by
  choose V hV t _ ht using hJ
  have cov : TopologicalSpace.IsOpenCover (fun x : X => (V x).1) := by
    apply TopologicalSpace.IsOpenCover.mk
    refine top_unique (fun x _ => ?_)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hV x⟩
  refine ⟨X.openCoverOfIsOpenCover _ cov, fun i => ?_⟩
  have : IsAffine (V i).1.toScheme := (V i).2
  refine ⟨this, (V i).1.topIso.inv (t i), ?_⟩
  change (J.comap (V i).1.ι).ideal ⟨⊤, isAffineOpen_top (V i).1.toScheme⟩ = _
  rw [J.comap_ι_eq_ofIdealTop_span_singleton (V i) (ht i),
    Scheme.IdealSheafData.ideal_top_ofIdealTop]
  rfl

variable {I : S.IdealSheafData} {U D K : Over S} {i : K ⟶ U} {j : K ⟶ D}

private lemma openEq (H : IsCartierPatch I i j) (r : X ⟶ S) [IsAffine X]
    (t : Γ(X, ⊤)) (ht : (I.comap r).ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.span {t}) :
    (X.basicOpen t : Set X) = r ⁻¹' Set.range U.hom := by
  have := H.openImmersion
  change _ = r ⁻¹' (U.hom.opensRange : Set S)
  rw [H.complement]
  ext x
  change x ∈ X.basicOpen t ↔ r x ∉ I.support
  have e := Scheme.IdealSheafData.mem_support_iff_of_mem (I := I.comap r) (x := x)
    (U := ⟨⊤, isAffineOpen_top X⟩) trivial
  rw [ht, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton, I.support_comap] at e
  change r x ∈ I.support ↔ x ∉ X.basicOpen t at e
  exact (not_congr e).trans not_not |>.symm

private lemma openLift (H : IsCartierPatch I i j) (r : X ⟶ S) [IsAffine X]
    (t : Γ(X, ⊤)) (ht : (I.comap r).ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.span {t}) :
    ∃ s : (X.basicOpen t).toScheme ⟶ U.left, (X.basicOpen t).ι ≫ r = s ≫ U.hom := by
  have := H.openImmersion
  have h : Set.range ((X.basicOpen t).ι ≫ r) ⊆ Set.range U.hom := by
    rintro _ ⟨x, rfl⟩
    change (X.basicOpen t).ι x ∈ r ⁻¹' Set.range U.hom
    rw [← openEq H r t ht, ← Scheme.Opens.range_ι]
    exact ⟨x, rfl⟩
  exact ⟨_, (IsOpenImmersion.lift_fac _ _ h).symm⟩

/-- Restriction to the complement detects maps to a relatively affine scheme. -/
lemma hom_ext (H : IsCartierPatch I i j) (r : X ⟶ S) [Flat r]
    (z : Z ⟶ S) [IsAffineHom z] (a b : X ⟶ Z) (ha : a ≫ z = r) (hb : b ≫ z = r)
    (e : ∀ {T : Scheme.{u}} (w : T ⟶ X) (s : T ⟶ U.left), w ≫ r = s ≫ U.hom →
      w ≫ a = w ≫ b) : a = b := by
  obtain ⟨𝒰, h𝒰⟩ := charts _ (H.cartier.comap_of_flat r)
  apply 𝒰.hom_ext
  intro k
  obtain ⟨_, t, ht⟩ := h𝒰 k
  rw [← I.comap_comp] at ht
  obtain ⟨s, hs⟩ := openLift H _ t ht
  let a' := pullback.lift (𝒰.f k ≫ a) (𝟙 _) (show (𝒰.f k ≫ a) ≫ z = 𝟙 _ ≫ 𝒰.f k ≫ r by simp [ha])
  let b' := pullback.lift (𝒰.f k ≫ b) (𝟙 _) (show (𝒰.f k ≫ b) ≫ z = 𝟙 _ ≫ 𝒰.f k ≫ r by simp [hb])
  have eq : a' = b' := by
    apply affineExt (regular _ (H.cartier.comap_of_flat (𝒰.f k ≫ r)) t ht)
    apply pullback.hom_ext
    · simpa [a', b'] using e (((𝒰.X k).basicOpen t).ι ≫ 𝒰.f k) s (by rw [Category.assoc, hs])
    · simp [a', b']
  simpa [a', b'] using congrArg (· ≫ pullback.fst z (𝒰.f k ≫ r)) eq

private lemma divisorLift (H : IsCartierPatch I i j) (r : X ⟶ S) :
    ∃ v : (I.comap r).subscheme ⟶ Limits.pullback r D.hom,
      v ≫ pullback.fst _ _ = (I.comap r).subschemeι := by
  have := H.over_divisor
  let q := pullback.snd D.hom I.subschemeι
  let l := (I.comapIso r).hom ≫ pullback.snd r I.subschemeι
  have e : (I.comap r).subschemeι ≫ r = (l ≫ inv q ≫ pullback.fst _ _) ≫ D.hom := by
    dsimp [l, q]
    rw [Category.assoc, Category.assoc, Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc,
      ← pullback.condition, I.comapIso_hom_fst_assoc]
  exact ⟨_, pullback.lift_fst _ _ e⟩

private lemma cartierOnSecond (H : IsCartierPatch I i j) (r : X ⟶ S) [Flat r] :
    ((I.comap r).comap (pullback.fst r D.hom)).IsInvertible := by
  rw [← I.comap_comp, pullback.condition, I.comap_comp]
  exact H.pullback_cartier.comap_of_flat _

/-- Test agreement of a local map with the prescribed map on one piece. -/
private def Agrees {V : Scheme.{u}} {r : X ⟶ S} {u : V ⟶ S}
    (a : Limits.pullback r u ⟶ Z) (x : Y ⟶ X) (f : Y ⟶ Z) : Prop :=
  ∀ {T : Scheme.{u}} (w : T ⟶ Y) (s : T ⟶ V) (e : (w ≫ x) ≫ r = s ≫ u),
    w ≫ f = pullback.lift (w ≫ x) s e ≫ a

/-- The two maps agree on every test scheme mapping into the overlap. -/
private def Matching {r : X ⟶ S} (a : Limits.pullback r U.hom ⟶ Z)
    (b : Limits.pullback r D.hom ⟶ Z) : Prop :=
  ∀ {T : Scheme.{u}} (w : T ⟶ X) (s : T ⟶ U.left) (d : T ⟶ D.left)
    (e : w ≫ r = s ≫ U.hom) (e' : w ≫ r = d ≫ D.hom),
    pullback.lift w s e ≫ a = pullback.lift w d e' ≫ b

private lemma chartGlue (H : IsCartierPatch I i j) (r : X ⟶ S) (z : Z ⟶ S) [IsAffineHom z]
    (a : Limits.pullback r U.hom ⟶ Z) (b : Limits.pullback r D.hom ⟶ Z)
    (ha : a ≫ z = pullback.fst _ _ ≫ r) (hb : b ≫ z = pullback.fst _ _ ≫ r)
    (hab : Matching a b) (x : Y ⟶ X) [IsAffine Y] [Flat (x ≫ r)]
    (t : Γ(Y, ⊤)) (ht : (I.comap (x ≫ r)).ideal ⟨⊤, isAffineOpen_top Y⟩ = Ideal.span {t}) :
    ∃ f : Y ⟶ Z, f ≫ z = x ≫ r ∧ Agrees a x f ∧ Agrees b x f := by
  have := H.affine
  have := H.openImmersion
  let l := x ≫ r
  let g := pullback.fst l D.hom
  let d := pullback.snd l D.hom
  let o := (Y.basicOpen t).ι
  let o' := ((Limits.pullback l D.hom).basicOpen (g.appTop t)).ι
  obtain ⟨s, hs⟩ := openLift H l t ht
  obtain ⟨v, hv⟩ := divisorLift H l
  have eu : (o ≫ x) ≫ r = s ≫ U.hom := (Category.assoc _ _ _).trans hs
  have ed : (g ≫ x) ≫ r = d ≫ D.hom := (Category.assoc _ _ _).trans pullback.condition
  let au := pullback.lift (o ≫ x) s eu ≫ a
  let bd := pullback.lift (g ≫ x) d ed ≫ b
  have eau : au ≫ z = o ≫ l := by simp [au, ha, l]
  have ebd : bd ≫ z = g ≫ l := by simp [bd, hb, l]
  -- Work in the affine target over the chart, keeping its projection to the chart.
  let A := pullback.lift au o eau
  let B := pullback.lift bd g ebd
  have sub : Set.range (o' ≫ g) ⊆ Set.range o := by
    rw [show Set.range o = (Y.basicOpen t : Set Y) from Scheme.Opens.range_ι _]
    rintro _ ⟨w, rfl⟩
    change o' w ∈ g ⁻¹ᵁ Y.basicOpen t
    rw [g.preimage_basicOpen]
    exact w.property
  let p := IsOpenImmersion.lift o (o' ≫ g) sub
  have hp : p ≫ o = o' ≫ g := IsOpenImmersion.lift_fac _ _ _
  have eq : p ≫ A = o' ≫ B := by
    apply pullback.hom_ext
    · have h₁ : (o' ≫ g ≫ x) ≫ r = (p ≫ s) ≫ U.hom := by
        rw [Category.assoc p, ← hs, ← Category.assoc p, hp, Category.assoc,
          Category.assoc, Category.assoc]
      have h₂ : (o' ≫ g ≫ x) ≫ r = (o' ≫ d) ≫ D.hom := by rw [Category.assoc, ed, Category.assoc]
      simp only [A, B, au, bd, Category.assoc, pullback.lift_fst]
      rw [← Category.assoc p, ← Category.assoc o']
      refine Eq.trans ?_ ((hab _ _ _ h₁ h₂).trans ?_)
      · congr 1
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc p, hp,
            Category.assoc]
        · simp
      · congr 1
        apply pullback.hom_ext <;> simp
    · simpa [A, B] using hp
  obtain ⟨F, hF, hF'⟩ := affineGlue _ (H.cartier.comap_of_flat l) t ht g
    (cartierOnSecond H l) v hv A B p hp eq
  have hsec : F ≫ pullback.snd z l = 𝟙 _ := by
    apply affineExt (regular _ (H.cartier.comap_of_flat l) t ht)
    rw [← Category.assoc, hF, pullback.lift_snd, Category.comp_id]
  let f := F ≫ pullback.fst z l
  have hu : o ≫ f = au := by dsimp only [f]; rw [← Category.assoc, hF, pullback.lift_fst]
  have hd : g ≫ f = bd := by dsimp only [f]; rw [← Category.assoc, hF', pullback.lift_fst]
  refine ⟨f, ?_, ?_, ?_⟩
  · dsimp only [f]
    rw [Category.assoc, pullback.condition, ← Category.assoc, hsec, Category.id_comp]
  · intro T w u e
    have subw : Set.range w ⊆ Set.range o := by
      rw [show Set.range o = (Y.basicOpen t : Set Y) from Scheme.Opens.range_ι _, openEq H l t ht]
      rintro _ ⟨y, rfl⟩
      exact ⟨u y, congr($(e.symm) y)⟩
    let k := IsOpenImmersion.lift o w subw
    have hk : k ≫ o = w := IsOpenImmersion.lift_fac _ _ _
    have ks : k ≫ s = u := by
      rw [← cancel_mono U.hom, Category.assoc, ← hs, ← Category.assoc, hk, ← e, Category.assoc]
    rw [show w ≫ f = k ≫ au by rw [← hu, ← Category.assoc k, hk]]
    dsimp only [au]
    rw [← Category.assoc k]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc, hk]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ks]
  · intro T w u e
    let k := pullback.lift w u (show w ≫ l = u ≫ D.hom by rw [← e, Category.assoc])
    calc w ≫ f = k ≫ g ≫ f := by rw [← Category.assoc k, pullback.lift_fst]
         _ = _ := by
           rw [hd]
           dsimp only [bd]
           rw [← Category.assoc k]
           congr 1
           apply pullback.hom_ext <;> simp [k, g, d]

private lemma agreeCover {V : Scheme.{u}} {r : X ⟶ S} {u : V ⟶ S} (a : Limits.pullback r u ⟶ Z)
    (𝒰 : X.OpenCover.{u}) (f : X ⟶ Z) (hf : ∀ k, Agrees a (𝒰.f k) (𝒰.f k ≫ f)) :
    pullback.fst r u ≫ f = a := by
  let q := pullback.fst r u
  apply (𝒰.pullback₁ q).hom_ext
  intro k
  let w := pullback.fst q (𝒰.f k)
  let y := pullback.snd q (𝒰.f k)
  have ew : w ≫ q = y ≫ 𝒰.f k := pullback.condition
  have e : (y ≫ 𝒰.f k) ≫ r = (w ≫ pullback.snd r u) ≫ u := by
    rw [← ew, Category.assoc, pullback.condition, Category.assoc]
  change w ≫ q ≫ f = w ≫ a
  rw [← Category.assoc, ew, Category.assoc, hf k y _ e]
  congr 1
  apply pullback.hom_ext
  · exact (pullback.lift_fst _ _ _).trans ew.symm
  · exact pullback.lift_snd _ _ _

/-- Gluing for an arbitrary flat source and affine target over the base. -/
private lemma glue (H : IsCartierPatch I i j) (r : X ⟶ S) [Flat r] (z : Z ⟶ S) [IsAffineHom z]
    (a : Limits.pullback r U.hom ⟶ Z) (b : Limits.pullback r D.hom ⟶ Z)
    (ha : a ≫ z = pullback.fst _ _ ≫ r) (hb : b ≫ z = pullback.fst _ _ ≫ r)
    (hab : Matching a b) :
    ∃ f : X ⟶ Z, f ≫ z = r ∧ pullback.fst r U.hom ≫ f = a ∧ pullback.fst r D.hom ≫ f = b := by
  obtain ⟨𝒰, h𝒰⟩ := charts _ (H.cartier.comap_of_flat r)
  have localMap (k : 𝒰.I₀) : ∃ f : 𝒰.X k ⟶ Z,
      f ≫ z = 𝒰.f k ≫ r ∧ Agrees a (𝒰.f k) f ∧ Agrees b (𝒰.f k) f := by
    obtain ⟨_, t, ht⟩ := h𝒰 k
    rw [← I.comap_comp] at ht
    exact chartGlue H r z a b ha hb hab (𝒰.f k) t ht
  choose f hf hfa hfb using localMap
  have compatible (k m : 𝒰.I₀) : pullback.fst (𝒰.f k) (𝒰.f m) ≫ f k =
      pullback.snd (𝒰.f k) (𝒰.f m) ≫ f m := by
    let l := pullback.fst (𝒰.f k) (𝒰.f m)
    let n := pullback.snd (𝒰.f k) (𝒰.f m)
    have el : l ≫ 𝒰.f k = n ≫ 𝒰.f m := pullback.condition
    apply hom_ext H (l ≫ 𝒰.f k ≫ r) z
    · rw [Category.assoc, hf]
    · rw [Category.assoc, hf, ← Category.assoc l, el, Category.assoc]
    intro T w s e
    have ek : ((w ≫ l) ≫ 𝒰.f k) ≫ r = s ≫ U.hom := by simpa only [Category.assoc] using e
    have eq : (w ≫ l) ≫ 𝒰.f k = (w ≫ n) ≫ 𝒰.f m := by rw [Category.assoc, el, Category.assoc]
    have em : ((w ≫ n) ≫ 𝒰.f m) ≫ r = s ≫ U.hom := by rw [← eq, ek]
    rw [← Category.assoc w l, ← Category.assoc w n, hfa k _ _ ek, hfa m _ _ em]
    congr 1
    apply pullback.hom_ext <;> simp only [pullback.lift_fst, pullback.lift_snd, eq]
  let F := 𝒰.glueMorphisms f compatible
  have hF (k : 𝒰.I₀) : 𝒰.f k ≫ F = f k := 𝒰.ι_glueMorphisms _ _ k
  refine ⟨F, 𝒰.hom_ext _ _ fun k => ?_, agreeCover a 𝒰 F fun k => ?_, agreeCover b 𝒰 F fun k => ?_⟩
  · rw [← Category.assoc, hF, hf]
  · rw [hF]; exact hfa k
  · rw [hF]; exact hfb k

private lemma injMap (H : IsCartierPatch I i j) {V W : Over S} [Flat V.hom] [IsAffineHom W.hom]
    {f g : V ⟶ W} (e : (Over.pullback U.hom).map f = (Over.pullback U.hom).map g) : f = g := by
  apply Over.OverMorphism.ext
  apply hom_ext H V.hom W.hom _ _ (Over.w f) (Over.w g)
  intro T w s h
  have eq := congrArg (fun a => a.left ≫ pullback.fst W.hom U.hom) e
  simp only [Over.pullback_map_left, pullback.lift_fst] at eq
  simpa only [pullback.lift_fst_assoc] using congrArg (pullback.lift w s h ≫ ·) eq

private lemma overBase {V W : Over S} {T : Scheme.{u}} {u : T ⟶ S}
    (a : (Over.pullback u).obj V ⟶ (Over.pullback u).obj W) :
    (a.left ≫ pullback.fst W.hom u) ≫ W.hom = pullback.fst V.hom u ≫ V.hom := by
  rw [Category.assoc, pullback.condition, pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ u) (Over.w a)

private lemma mapEq {V W : Over S} (f : V ⟶ W) {T : Scheme.{u}} {u : T ⟶ S}
    (a : (Over.pullback u).obj V ⟶ (Over.pullback u).obj W)
    (h : pullback.fst V.hom u ≫ f.left = a.left ≫ pullback.fst W.hom u) :
    (Over.pullback u).map f = a := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact (pullback.lift_fst _ _ _).trans h
  · exact (Over.w _).trans (Over.w _).symm

open CategoryTheory.MonoidalCategory CategoryTheory.Functor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

variable {G : GroupScheme S} {P : FppfTorsor G} {W : Over S} [ModObj G.X W]

/-- Test the action diagram after restriction to the complement. -/
private lemma isModHom (H : IsCartierPatch I i j) [Flat G.X.hom] [IsAffineHom W.hom]
    (f : P.X ⟶ W) (s : ((restrictPatch G i j).obj P).Section W)
    (e : (Over.pullback U.hom).map f = s.a.hom) : IsModHom G.X f := by
  have : Flat (G.X ⊗ P.X).hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  let F := Over.pullback U.hom
  refine ⟨injMap H ?_⟩
  apply (cancel_epi (LaxMonoidal.μ F G.X P.X)).mp
  change LaxMonoidal.μ F G.X P.X ≫ F.map (γ[G.X, P.X] ≫ f) =
    LaxMonoidal.μ F G.X P.X ≫ F.map (G.X ◁ f ≫ γ[G.X, W])
  rw [F.map_comp, F.map_comp, ← Category.assoc, ← Category.assoc, ← LaxMonoidal.μ_natural_right,
    Category.assoc]
  change F.map f = s.a.hom at e
  rw [e]
  exact IsModHom.smul_hom (A := ((baseChange U.hom).obj G).X) (f := s.a.hom)

private lemma matching (H : IsCartierPatch I i j) (s : ((restrictPatch G i j).obj P).Section W) :
    Matching (r := P.X.hom) (U := U) (D := D)
      (s.a.hom.left ≫ pullback.fst W.hom U.hom) (s.b.hom.left ≫ pullback.fst W.hom D.hom) := by
  intro T w u d eu ed
  -- Lift the test to the iterated pullback on the U side of the overlap.
  let k := H.overlap.lift u d (eu.symm.trans ed)
  let a := pullback.lift w u eu
  let b := pullback.lift w d ed
  let c := ((restrictPatch G i j).obj P).e.iso.hom
  let π := projection G i (P.pullback U.hom)
  let ρ := projection G j (P.pullback D.hom)
  have h : a ≫ (P.pullback U.hom).X.hom = k ≫ i.left :=
    (pullback.lift_snd _ _ _).trans (H.overlap.lift_fst _ _ _).symm
  let l := pullback.lift a k h
  have hl : l ≫ π = a := pullback.lift_fst _ _ _
  have hlk : l ≫ ((reindex G i).obj (P.pullback U.hom)).X.hom = k := pullback.lift_snd _ _ _
  have hkj : k ≫ j.left = d := H.overlap.lift_snd _ _ _
  have hc : c.left ≫ ((reindex G j).obj (P.pullback D.hom)).X.hom =
      ((reindex G i).obj (P.pullback U.hom)).X.hom := Over.w c
  have hρ : ρ ≫ pullback.snd P.X.hom D.hom =
      ((reindex G j).obj (P.pullback D.hom)).X.hom ≫ j.left := pullback.condition
  have hl' : l ≫ c.left ≫ ρ = b := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, restrictPatch_e_fst, ← Category.assoc l, hl,
        pullback.lift_fst, pullback.lift_fst]
    · rw [Category.assoc, Category.assoc, hρ, ← Category.assoc c.left, hc,
        ← Category.assoc l, hlk, hkj, pullback.lift_snd]
  have he : c.left ≫ ρ ≫ s.b.hom.left ≫ pullback.fst W.hom D.hom =
      π ≫ s.a.hom.left ≫ pullback.fst W.hom U.hom := s.comm
  change a ≫ _ = b ≫ _
  rw [← hl, ← hl']
  simp only [Category.assoc]
  exact congrArg (l ≫ ·) he.symm

end CartierGluing

open CartierGluing

/-- Equivariant maps on a fixed torsor under a flat group glue uniquely along a Cartier patch. -/
theorem cartierSectionStatement : CartierSectionStatement.{u} := by
  intro S G _ P Z _ _ I U D K i j H
  constructor
  · intro a b e
    apply EquivariantMap.ext
    apply injMap H
    exact congrArg (fun s : ((restrictPatch G i j).obj P).Section Z => s.a.hom) e
  · intro s
    obtain ⟨f, hf, ha, hb⟩ := glue H P.X.hom Z.hom _ _ (overBase s.a.hom) (overBase s.b.hom)
      (matching H s)
    let F : P.X ⟶ Z := Over.homMk f hf
    have ea := mapEq F s.a.hom ha
    have eb := mapEq F s.b.hom hb
    have := CartierGluing.isModHom H F s ea
    exact ⟨⟨F, fun g p => IsModHom.map_smul F g p⟩,
      Patch.Section.ext (EquivariantMap.ext ea) (EquivariantMap.ext eb)⟩

end Langlands.GroupScheme.FppfTorsor
