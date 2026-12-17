import Langlands.Ngo.Counting.LatticeTransitionGeometry
import Langlands.Ngo.Counting.LatticeOrbitProof
import Langlands.GroupScheme.HomogeneousQuotientComparison
import Langlands.GroupScheme.SemidirectProduct

/-! # Kernel torsors for a transition between discrete quotients -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint

universe u

namespace LatticeTransition

section Descent

variable {S : Scheme.{u}}

/-- Two sections of possibly different quotients lift on a common étale cover. -/
private theorem liftPair {X Y A B T : Over S} (p : X ⟶ Y) (q : A ⟶ B)
    [Etale p.left] [Surjective p.left] [Etale q.left] [Surjective q.left]
    (y : T ⟶ Y) (b : T ⟶ B) :
    ∃ (V : Over S) (v : V ⟶ T) (x : V ⟶ X) (a : V ⟶ A),
      EffectiveEpi v.left ∧ v ≫ y = x ≫ p ∧ v ≫ b = a ≫ q := by
  have liftOne : ∀ {U M N : Over S} (r : M ⟶ N) [Etale r.left] [Surjective r.left]
      (z : U ⟶ N), ∃ (W : Over S) (w : W ⟶ U) (m : W ⟶ M),
        Etale w.left ∧ Surjective w.left ∧ w ≫ z = m ≫ r := by
    intro U M N r _ _ z
    let W : Over S := Over.mk (pullback.fst z.left r.left ≫ U.hom)
    let w : W ⟶ U := Over.homMk (pullback.fst z.left r.left) rfl
    let m : W ⟶ M := Over.homMk (pullback.snd z.left r.left) (by
      rw [← Over.w r, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w z]
      rfl)
    refine ⟨W, w, m, ?_, ?_, Over.OverMorphism.ext pullback.condition⟩
    · change Etale (pullback.fst z.left r.left)
      infer_instance
    · change Surjective (pullback.fst z.left r.left)
      infer_instance
  obtain ⟨W, w, x, hwe, hws, hw⟩ := liftOne p y
  obtain ⟨V, v, a, hve, hvs, hv⟩ := liftOne q (w ≫ b)
  refine ⟨V, v ≫ w, v ≫ x, a, ?_, by rw [Category.assoc, hw, Category.assoc],
    by rw [Category.assoc, hv]⟩
  change EffectiveEpi (v.left ≫ w.left)
  infer_instance

variable {G Q' Q : GroupScheme S} {X Y' Y : Over S}
    {q' : G ⟶ Q'} {q : G ⟶ Q} {f : Q' ⟶ Q}
    {a : SchemeAction G X} {b' : SchemeAction Q' Y'} {b : SchemeAction Q Y}
    {π' : X ⟶ Y'} {π : X ⟶ Y} {r : Y' ⟶ Y}

/-- Multiplicativity of the comparison can be checked on lifts. -/
private theorem comparisonHom [Etale q'.hom.hom.left] [Surjective q'.hom.hom.left]
    (h : ∃! t : Q'.X ⟶ Q.X, q'.hom.hom ≫ t = q.hom.hom) :
    ∃! f : Q' ⟶ Q, q' ≫ f = q := by
  obtain ⟨t, ht, hu⟩ := h
  have : IsMonHom t := by
    apply Semidirect.isMonHom_of_mul_comp
    intro T x y
    obtain ⟨V, v, g, h, hv, hg, hh⟩ := liftPair q'.hom.hom q'.hom.hom x y
    have : Epi v := Over.epi_of_epi_left v
    apply (cancel_epi v).mp
    rw [← Category.assoc, MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc,
      ← Category.assoc v y, hg, hh, ← MonObj.mul_comp, Category.assoc, ht,
      MonObj.mul_comp, Category.assoc, Category.assoc, ht]
  refine ⟨Grp.homMk t, Grp.hom_ext _ _ ht, ?_⟩
  intro f hf
  apply Grp.hom_ext
  exact hu _ (congrArg (fun j => j.hom.hom) hf)

/-- Equivariance descends after lifting both arguments. -/
private theorem equivariant [Etale q'.hom.hom.left] [Surjective q'.hom.hom.left]
    [Etale π'.left] [Surjective π'.left]
    (hf : q' ≫ f = q) (hr : π' ≫ r = π)
    (h' : IsActionMap a b' q' π') (h : IsActionMap a b q π) :
    IsActionMap b' b f r := by
  intro T d y
  obtain ⟨V, v, g, x, hv, hg, hx⟩ := liftPair q'.hom.hom π' d y
  have : Epi v := Over.epi_of_epi_left v
  apply (cancel_epi v).mp
  have hf' : q'.hom.hom ≫ f.hom.hom = q.hom.hom := congrArg (fun j => j.hom.hom) hf
  rw [← Category.assoc, b'.naturality, b.naturality, ← Category.assoc v d,
    ← Category.assoc v y, hg, hx, ← h', Category.assoc, hr, h,
    Category.assoc, hf', Category.assoc, hr]

/-- A point of the transition kernel fixing a section is trivial. Lift the
point and section, then compare the lift with the unique fine transporter. -/
private theorem kernel_free [Etale q'.hom.hom.left] [Surjective q'.hom.hom.left]
    (hf : q' ≫ f = q) (h' : IsActionMap a b' q' π')
    (ht' : IsKernelTorsor a q' π') (ht : IsKernelTorsor a q π)
    {T : Over S} (d : T ⟶ Q'.X) (y : T ⟶ Y')
    (hd : d ≫ f.hom.hom = 1) (hy : b'.act d y = y) : d = 1 := by
  have he := ht'.1
  have hs := ht'.2.1
  obtain ⟨V, v, g, x, hv, hg, hx⟩ := liftPair q'.hom.hom π' d y
  have : Epi v := Over.epi_of_epi_left v
  apply (cancel_epi v).mp
  rw [hg, MonObj.comp_one]
  have hq : q'.hom.hom ≫ f.hom.hom = q.hom.hom := congrArg (fun j => j.hom.hom) hf
  have hgq : g ≫ q.hom.hom = 1 := by
    rw [← hq, ← Category.assoc, ← hg, Category.assoc, hd, MonObj.comp_one]
  have hx' : x ≫ π' = a.act g x ≫ π' := by
    rw [h', ← hx, ← hg, ← b'.naturality, hy]
  obtain ⟨g', hg'q', hg'x⟩ := ((ht'.2.2 V x).2 _ hx').exists
  have hg'q : g' ≫ q.hom.hom = 1 := by
    rw [← hq, ← Category.assoc, hg'q', MonObj.one_comp]
  have e := ((ht.2.2 V x).2 _ ((ht.2.2 V x).1 g hgq).symm).unique
    (y₁ := g) (y₂ := g') ⟨hgq, rfl⟩ ⟨hg'q, hg'x⟩
  rw [e, hg'q']

/-- Freeness of the kernel yields uniqueness of every transporter. -/
private theorem transporter_unique [Etale q'.hom.hom.left] [Surjective q'.hom.hom.left]
    (hf : q' ≫ f = q) (h' : IsActionMap a b' q' π')
    (ht' : IsKernelTorsor a q' π') (ht : IsKernelTorsor a q π)
    {T : Over S} (d e : T ⟶ Q'.X) (y : T ⟶ Y')
    (hd : d ≫ f.hom.hom = 1) (he : e ≫ f.hom.hom = 1)
    (h : b'.act d y = b'.act e y) : d = e := by
  apply inv_mul_eq_one.mp
  apply kernel_free hf h' ht' ht _ y
  · rw [MonObj.mul_comp, GrpObj.inv_comp, hd, he, inv_mul_cancel]
  · rw [b'.act_mul, ← h, ← b'.act_mul, inv_mul_cancel, b'.act_one]

/-- Lift the two sections together and project their coarse transporter.
By uniqueness it descends through the effective epimorphism. -/
private theorem transitionTorsor [Etale q'.hom.hom.left] [Surjective q'.hom.hom.left]
    (hf : q' ≫ f = q) (hr : π' ≫ r = π)
    (h' : IsActionMap a b' q' π') (h : IsActionMap b' b f r)
    (ht' : IsKernelTorsor a q' π') (ht : IsKernelTorsor a q π)
    (her : Etale r.left) (hsr : Surjective r.left) : IsKernelTorsor b' f r := by
  refine ⟨her, hsr, fun T y => ⟨?_, ?_⟩⟩
  · intro d hd
    rw [h, hd, b.act_one]
  intro z hyz
  have he := ht'.1
  have hs := ht'.2.1
  obtain ⟨V, v, x, w, hv, hx, hw⟩ := liftPair π' π' y z
  have : Epi v := Over.epi_of_epi_left v
  have hxw : x ≫ π = w ≫ π := by
    rw [← hr, ← Category.assoc, ← Category.assoc, ← hx, ← hw,
      Category.assoc, hyz, Category.assoc]
  obtain ⟨g, hg, hgw⟩ := ((ht.2.2 V x).2 w hxw).exists
  let d := g ≫ q'.hom.hom
  have hd : d ≫ f.hom.hom = 1 := by
    have hq : q'.hom.hom ≫ f.hom.hom = q.hom.hom := congrArg (fun j => j.hom.hom) hf
    unfold d
    rw [Category.assoc, hq, hg]
  have hdy : b'.act d (v ≫ y) = v ≫ z := by
    rw [hx, hw, ← h', hgw]
  have hglue : ∀ (U : Over S) (i j : U ⟶ V), i ≫ v = j ≫ v → i ≫ d = j ≫ d := by
    intro U i j hij
    apply transporter_unique hf h' ht' ht _ _ ((i ≫ v) ≫ y)
    · rw [Category.assoc, hd, MonObj.comp_one]
    · rw [Category.assoc, hd, MonObj.comp_one]
    · rw [Category.assoc, ← b'.naturality, hdy, ← Category.assoc i v z,
        ← Category.assoc i v y, hij, Category.assoc, Category.assoc, ← b'.naturality, hdy]
  let D := HomogeneousQuotientComparison.desc v d hglue
  have hD : v ≫ D = d := HomogeneousQuotientComparison.fac_desc v d hglue
  have hDf : D ≫ f.hom.hom = 1 := by
    apply (cancel_epi v).mp
    rw [← Category.assoc, hD, hd, MonObj.comp_one]
  have hDy : b'.act D y = z := by
    apply (cancel_epi v).mp
    rw [b'.naturality, hD, hdy]
  exact ⟨D, ⟨hDf, hDy⟩, fun e he =>
    transporter_unique hf h' ht' ht e D y he.1 hDf (he.2.trans hDy.symm)⟩

end Descent

section Orbits

open ActionStabilizer
open Langlands.AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory Opposite

variable {k : Type u} [Field k] {G Q : CommGroupScheme (Spec (CommRingCat.of k))}

/-- Translation has trivial stabilizers even before taking geometric fibres. -/
private theorem regularStabilizers (G : CommGroupScheme (Spec (CommRingCat.of k))) :
    HasQuasiCompactGeometricStabilizers k G (ModObj.regular G.X) := by
  let a : SchemeAction G.toGrp G.X := ModObj.regular G.X
  have hi : IsIso (stabProj a) := by
    have h : stabGroup a = 1 := by
      apply mul_right_cancel (b := stabProj a)
      rw [one_mul]
      exact act_stabGroup_stabProj a
    refine ⟨stabLift a 1 (𝟙 _) (a.act_one _), ?_, stabLift_stabProj _ _ _ _⟩
    apply stab_hom_ext
    · rw [Category.assoc, stabLift_stabGroup, MonObj.comp_one, Category.id_comp, h]
    · rw [Category.assoc, stabLift_stabProj, Category.comp_id, Category.id_comp]
  have : IsIso (stabProj a).left := (Over.forget _).map_isIso _
  intro x
  change QuasiCompact (pullback.snd (stabProj a).left x.left)
  infer_instance

variable {L : DiscreteSubgroup k G} {q : G.toGrp ⟶ Q.toGrp}
    {X Y : Over (Spec (CommRingCat.of k))} {a : SchemeAction G.toGrp X} {π : X ⟶ Y}

/-- In a free represented orbit quotient the transporter is defined over the test itself. -/
private theorem orbitTransporter (hπ : IsOrbitQuotient L a π)
    (hfree : ∀ (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ X),
      Function.Injective (fun d : T ⟶ L.D.X => (a.restrict L.incl).act d x))
    {T : Over (Spec (CommRingCat.of k))} (x z : T ⟶ X) (h : x ≫ π = z ≫ π) :
    ∃! d : T ⟶ L.D.X, a.act (d ≫ L.incl.hom.hom) x = z := by
  simp only [← SchemeAction.restrict_act]
  exact (a.restrict L.incl).existsUnique_act_of_isFppfActionQuotient hfree hπ x z
    (ULift.ext h)

/-- The scheme kernel on every test is exactly the subgroup of translations. -/
private theorem quotientKernel (hq : IsGroupQuotient L q)
    {T : Over (Spec (CommRingCat.of k))} (g : T ⟶ G.X) :
    g ≫ q.hom.hom = 1 ↔ ∃ d : T ⟶ L.D.X, d ≫ L.incl.hom.hom = g := by
  let a : SchemeAction G.toGrp G.X := ModObj.regular G.X
  have hq' : IsOrbitQuotient L a q.hom.hom := hq
  constructor
  · intro hg
    have hfree : ∀ (U : Over (Spec (CommRingCat.of k))) (x : U ⟶ G.X),
        Function.Injective (fun d : U ⟶ L.D.X => (a.restrict L.incl).act d x) := by
      intro U x d e h
      have := L.mono
      simp only [SchemeAction.restrict_act] at h
      change (d ≫ L.incl.hom.hom) * x = (e ≫ L.incl.hom.hom) * x at h
      exact (cancel_mono L.incl.hom.hom).mp (mul_right_cancel h)
    obtain ⟨d, hd⟩ := (orbitTransporter hq' hfree 1 g (by rw [MonObj.one_comp, hg])).exists
    change (d ≫ L.incl.hom.hom) * 1 = g at hd
    exact ⟨d, (mul_one _).symm.trans hd⟩
  · rintro ⟨d, rfl⟩
    have e := congrArg (fun t => t.hom.app (op T) (⟨lift d (1 : T ⟶ G.X)⟩ :
        ((schemeYoneda _).obj (L.D.X ⊗ G.X)).obj (op T))) hq'.choose
    have eq : (a.restrict L.incl).act d (1 : T ⟶ G.X) ≫ q.hom.hom =
        (lift d (1 : T ⟶ G.X) ≫ snd L.D.X G.X) ≫ q.hom.hom := congrArg ULift.down e
    rw [SchemeAction.restrict_act, lift_snd, MonObj.one_comp] at eq
    change ((d ≫ L.incl.hom.hom) * 1) ≫ q.hom.hom = 1 at eq
    rwa [mul_one] at eq

/-- Apply the orbit theorem to translation to obtain the geometry of the
projection. The kernel on geometric points is the range of the lattice inclusion. -/
private theorem groupProjection [Finite k] [LocallyOfFiniteType G.X.hom]
    (horbit : LatticeOrbitStatement.{u}) (hq : IsGroupQuotient L q) :
    Etale q.hom.hom.left ∧ Surjective q.hom.hom.left ∧
    Function.Surjective (geometricHom k G Q q) ∧ (geometricHom k G Q q).ker = L.points := by
  obtain ⟨he, hs, hsurj, _⟩ := (horbit k G L G.X (ModObj.regular G.X)
    (regularStabilizers G)).2 Q.X q.hom.hom hq
  refine ⟨he, hs, hsurj, ?_⟩
  exact Subgroup.ext fun g => quotientKernel hq g

/-- The coarse quotient is constant on the fibres of the fine one. -/
private theorem factorGroup [Etale q.hom.hom.left] [Surjective q.hom.hom.left]
    {R : CommGroupScheme (Spec (CommRingCat.of k))} {t : G.toGrp ⟶ R.toGrp}
    (hq : IsGroupQuotient L q) (ht : L.incl.hom.hom ≫ t.hom.hom = 1) :
    ∃! f : Q.toGrp ⟶ R.toGrp, q ≫ f = t := by
  apply comparisonHom
  have he : ∀ (T : Over (Spec (CommRingCat.of k))) (x y : T ⟶ G.X),
      x ≫ q.hom.hom = y ≫ q.hom.hom → x ≫ t.hom.hom = y ≫ t.hom.hom := by
    intro T x y hxy
    have h : (x / y) ≫ q.hom.hom = 1 := by rw [GrpObj.div_comp, hxy, div_self']
    obtain ⟨d, hd⟩ := (quotientKernel hq _).mp h
    apply div_eq_one.mp
    rw [← GrpObj.div_comp, ← hd, Category.assoc, ht, MonObj.comp_one]
  exact ⟨HomogeneousQuotientComparison.desc _ _ he,
    HomogeneousQuotientComparison.fac_desc _ _ he,
    HomogeneousQuotientComparison.desc_unique _ _ he⟩

/-- The kernel of the group quotient acts simply transitively on the
sections of every nonempty fibre of the orbit quotient. -/
private theorem quotientTorsor [Finite k] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType X.hom] (horbit : LatticeOrbitStatement.{u})
    (hq : IsGroupQuotient L q) (ha : HasQuasiCompactGeometricStabilizers k G a)
    (hπ : IsOrbitQuotient L a π) (b : SchemeAction Q.toGrp Y) (hb : IsActionMap a b q π) :
    IsKernelTorsor a q π := by
  obtain ⟨hfree, horb⟩ := horbit k G L X a ha
  obtain ⟨he, hs, _⟩ := horb Y π hπ
  refine ⟨he, hs, fun T x => ⟨?_, ?_⟩⟩
  · intro g hg
    rw [hb, hg, b.act_one]
  intro z hxz
  obtain ⟨d, hd, hu⟩ := orbitTransporter hπ hfree x z hxz
  refine ⟨d ≫ L.incl.hom.hom, ⟨(quotientKernel hq _).mpr ⟨d, rfl⟩, hd⟩, ?_⟩
  rintro g ⟨hg, hgz⟩
  obtain ⟨e, rfl⟩ := (quotientKernel hq g).mp hg
  rw [hu e hgz]

end Orbits

section Components

/-- Quotienting by subgroups carried isomorphically to one another
preserves the kernel of a surjection. -/
private theorem kernelOnQuotients {A B : Type u} [CommGroup A] [CommGroup B]
    (p : A →* B) (hp : Function.Surjective p) (N : Subgroup A) (M : Subgroup B)
    (him : N.map p = M) (hinj : ∀ x ∈ N, p x = 1 → x = 1) :
    ∃ u : A ⧸ N →* B ⧸ M, Function.Surjective u ∧
      (∀ x, u (QuotientGroup.mk' N x) = QuotientGroup.mk' M (p x)) ∧
      Function.Injective ((QuotientGroup.mk' N).comp p.ker.subtype) ∧
      p.ker.map (QuotientGroup.mk' N) = u.ker := by
  have h : N ≤ M.comap p := Subgroup.map_le_iff_le_comap.mp him.le
  refine ⟨QuotientGroup.map N M p h, QuotientGroup.map_surjective_of_surjective N M p
    ((QuotientGroup.mk'_surjective M).comp hp) h, fun _ => rfl, ?_, ?_⟩
  · apply (injective_iff_map_eq_one _).mpr
    intro x hx
    exact Subtype.ext (hinj x.val ((QuotientGroup.eq_one_iff _).mp hx) x.property)
  · rw [QuotientGroup.ker_map, ← him, Subgroup.comap_map_eq, Subgroup.map_sup,
      QuotientGroup.map_mk'_self, bot_sup_eq]

variable {k : Type u} [Field k]
    {Q' Q : CommGroupScheme (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType Q'.X.hom] [LocallyOfFiniteType Q.X.hom]

/-- The triangle for the neutral groups identifies the kernel on geometric
points with the kernel of the induced map on components. -/
private theorem components (f : Q'.toGrp ⟶ Q.toGrp)
    (hs : Function.Surjective (geometricHom k Q' Q f))
    (e : finiteTypeIdentityComponent Q'.toGrp ≅ finiteTypeIdentityComponent Q.toGrp)
    (he : e.hom ≫ finiteTypeIdentityComponentι Q.toGrp =
      finiteTypeIdentityComponentι Q'.toGrp ≫ f) :
    let h := geometricHom k Q' Q f
    let c' := componentProjection k Q'
    ∃ u : componentGroup k Q' →* componentGroup k Q,
      Function.Surjective u ∧ (∀ g, u (c' g) = componentProjection k Q (h g)) ∧
      Function.Injective (c'.comp h.ker.subtype) ∧ h.ker.map c' = u.ker := by
  let A := CommAlgCat.of k (AlgebraicClosure k)
  let j := affinePointsTarget _ e.hom A
  let h := geometricHom k Q' Q f
  have comm : ∀ x, h (neutralInclusion k Q' x) = neutralInclusion k Q (j x) := by
    intro x
    change (x ≫ (finiteTypeIdentityComponentι Q'.toGrp).hom.hom) ≫ f.hom.hom =
      (x ≫ e.hom.hom.hom) ≫ (finiteTypeIdentityComponentι Q.toGrp).hom.hom
    rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, he]
  apply kernelOnQuotients h hs (neutralInclusion k Q').range (neutralInclusion k Q).range
  · apply le_antisymm
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨j x, (comm x).symm⟩
    · rintro _ ⟨y, rfl⟩
      let x := affinePointsTarget _ e.inv A y
      refine ⟨neutralInclusion k Q' x, ⟨x, rfl⟩, (comm x).trans ?_⟩
      apply congrArg (neutralInclusion k Q)
      change (y ≫ e.inv.hom.hom) ≫ e.hom.hom.hom = y
      rw [Category.assoc, ← Grp.comp_hom_hom, e.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  · rintro _ ⟨x, rfl⟩ hx
    rw [comm] at hx
    have hm : Mono (finiteTypeIdentityComponentι Q.toGrp).hom.hom := Over.mono_of_mono_left _
    have hj : j x = 1 := by
      apply (cancel_mono (finiteTypeIdentityComponentι Q.toGrp).hom.hom).mp
      rw [MonObj.one_comp]
      exact hx
    have hx' : x = 1 := by
      have h' := congrArg (fun z => z ≫ e.inv.hom.hom) hj
      change (x ≫ e.hom.hom.hom) ≫ e.inv.hom.hom = 1 ≫ e.inv.hom.hom at h'
      rwa [Category.assoc, ← Grp.comp_hom_hom, e.hom_inv_id, Grp.id_hom_hom,
        Category.comp_id, MonObj.one_comp] at h'
    rw [hx', map_one]

end Components

end LatticeTransition

open LatticeTransition

/-- Pass from the two represented group quotients to the transition and
compare its kernel on component groups and on orbit quotients. -/
theorem latticeTransition : LatticeTransitionStatement.{u} := by
  intro k _ _ G Q' Q _ _ _ L' L hle hfin q' q hq' hq
  obtain ⟨he', hs', hsurj', hk'⟩ := groupProjection latticeOrbit hq'
  obtain ⟨he, hs, hsurj, hk⟩ := groupProjection latticeOrbit hq
  obtain ⟨e', hne'⟩ := neutralComparison hk'
  obtain ⟨e, hne⟩ := neutralComparison hk
  refine ⟨factorGroup hq' (killsFine hle hk), ?_⟩
  intro f hf
  have hf' : q'.hom.hom ≫ f.hom.hom = q.hom.hom := congrArg (fun j => j.hom.hom) hf
  obtain ⟨hfinf, hef, hsf⟩ := finiteComparison hfin hsurj' hk' hk f hf'
  refine ⟨hfinf, hef, hsf, ?_, ?_⟩
  · apply components f _ (e'.symm ≪≫ e)
    · rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, hne, ← hf,
        ← Category.assoc (finiteTypeIdentityComponentι G.toGrp), ← hne',
        Category.assoc, e'.inv_hom_id_assoc]
    · intro x
      obtain ⟨g, rfl⟩ := hsurj x
      refine ⟨geometricHom k G Q' q' g, ?_⟩
      change (g ≫ q'.hom.hom) ≫ f.hom.hom = g ≫ q.hom.hom
      rw [Category.assoc, hf']
  · intro X Y' Y _ a b' b π' π r ha hπ' hπ hb' hb hr
    have ht' := quotientTorsor latticeOrbit hq' ha hπ' b' hb'
    have ht := quotientTorsor latticeOrbit hq ha hπ b hb
    have := ht'.1
    have := ht'.2.1
    have := ht.1
    have := ht.2.1
    obtain ⟨her, hsr⟩ := etaleComparison hr
    have heq := equivariant hf hr hb' hb
    exact ⟨heq, transitionTorsor hf hr hb' heq ht' ht her hsr⟩

end Langlands.Ngo.Counting
