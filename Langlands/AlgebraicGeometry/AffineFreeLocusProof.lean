import Langlands.AlgebraicGeometry.AffineFreeLocusAction
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! # Geometric fibres and the free locus theorem -/

noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Langlands.AlgebraicGeometry.AffineFreeLocus

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {G : Type v} [Group G]
  (ρ : G →* (B →ₐ[A] B)) (d : A)

/-- Factor a point through a separably closed field in the universe of its ring. -/
lemma small_field_factor {K : Type w} [Field K] [IsSepClosed K] (x : A →+* K) :
    ∃ (L : Type u) (_ : Field L) (_ : IsSepClosed L) (a : A →+* L) (i : L →+* K),
      i.comp a = x := by
  let p := RingHom.ker x
  have : p.IsPrime := RingHom.ker_isPrime x
  let j : p.ResidueField →+* K := Ideal.ResidueField.lift p x le_rfl fun _ h =>
    isUnit_iff_ne_zero.mpr h
  let := j.toAlgebra
  let i : SeparableClosure p.ResidueField →ₐ[p.ResidueField] K := IsSepClosed.lift
  refine ⟨SeparableClosure p.ResidueField, inferInstance, inferInstance,
    (algebraMap p.ResidueField _).comp (algebraMap A p.ResidueField), i.toRingHom, ?_⟩
  ext a
  exact (i.commutes (algebraMap A p.ResidueField a)).trans
    (Ideal.ResidueField.lift_algebraMap _ _ _ _ _)

private lemma into_open {L : Type u} [Field L] (x : A →+* L) (hx : x d ≠ 0) :
    ∃ a : Spec (.of L) ⟶ (base d).toScheme, a ≫ (base d).ι = Spec.map (CommRingCat.ofHom x) := by
  have hr : Set.range (Spec.map (CommRingCat.ofHom x)) ⊆ Set.range (base d).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p, rfl⟩
    exact (field_mem_base d x p).mpr hx
  exact ⟨IsOpenImmersion.lift _ _ hr, IsOpenImmersion.lift_fac _ _ hr⟩

/-- Existence of lifts for arbitrary field universe by étale lifting over a small field. -/
lemma exists_lift [Etale (cover B d)] [Surjective (cover B d)]
    {K : Type w} [Field K] [IsSepClosed K] (x : A →+* K) (hx : x d ≠ 0) :
    ∃ y : B →+* K, y.comp (algebraMap A B) = x := by
  obtain ⟨L, _, _, a, i, hi⟩ := small_field_factor x
  subst x
  have hd : a d ≠ 0 := fun h => hx (by rw [RingHom.comp_apply, h, map_zero])
  obtain ⟨p,hp⟩ := into_open d a hd
  obtain ⟨z,hz⟩ := (cover B d).surjective (p default)
  obtain ⟨q,hq,-⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (cover B d) p z hz
  obtain ⟨y,hy⟩ := Spec.map_surjective (q ≫ (source B d).ι)
  have he : CommRingCat.ofHom (algebraMap A B) ≫ y = CommRingCat.ofHom a := by
    apply Spec.map_injective
    unfold cover at hq
    rw [Spec.map_comp, hy, Category.assoc, ← morphismRestrict_ι, ← Category.assoc, hq, hp]
  refine ⟨i.comp y.hom, ?_⟩
  rw [RingHom.comp_assoc]
  exact congrArg i.comp (congrArg CommRingCat.Hom.hom he)

variable (hfree : ∀ g, g ≠ 1 → algebraMap A B d ∈ Ideal.span (Set.range fun b => ρ g b - b))
  {H : Type u} [Group H] (e : H ≃* G)
  (hp : IsPullback (freeAction ρ d hfree e).target (freeAction ρ d hfree e).source
    (cover B d) (cover B d))

include hp in
private lemma orbit_small {L : Type u} [Field L] (y z : B →+* L)
    (h : y.comp (algebraMap A B) = z.comp (algebraMap A B))
    (hy : y (algebraMap A B d) ≠ 0) : ∃ g : G, y.comp (ρ g⁻¹).toRingHom = z := by
  have hz : z (algebraMap A B d) ≠ 0 := (DFunLike.congr_fun h d) ▸ hy
  obtain ⟨a, ha⟩ := into_open (algebraMap A B d) y hy
  obtain ⟨b, hb⟩ := into_open (algebraMap A B d) z hz
  change a ≫ (source B d).ι = Spec.map (CommRingCat.ofHom y) at ha
  change b ≫ (source B d).ι = Spec.map (CommRingCat.ofHom z) at hb
  have hab : a ≫ cover B d = b ≫ cover B d := by
    rw [← cancel_mono (base d).ι, Category.assoc, Category.assoc, cover, morphismRestrict_ι,
      ← Category.assoc, ← Category.assoc b, ha, hb, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext h)
  obtain ⟨g,hg⟩ := connected_orbit ρ d hfree e hp a b hab
  refine ⟨g, ?_⟩
  have he : CommRingCat.ofHom (ρ g⁻¹).toRingHom ≫ CommRingCat.ofHom y =
      CommRingCat.ofHom z := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← ha, ← hb, Category.assoc, ← act_ι, ← Category.assoc, hg]
  exact congrArg CommRingCat.Hom.hom he

include hp in
/-- Pair the points before changing universe so that the two maps have a common field. -/
lemma unique_translate {K : Type w} [Field K] [IsSepClosed K] (y z : B →+* K)
    (h : y.comp (algebraMap A B) = z.comp (algebraMap A B))
    (hy : y (algebraMap A B d) ≠ 0) : ∃! g : G, y.comp (ρ g⁻¹).toRingHom = z := by
  let t : B ⊗[ℤ] B →ₐ[ℤ] K := Algebra.TensorProduct.lift y.toIntAlgHom z.toIntAlgHom
    fun _ _ => Commute.all _ _
  obtain ⟨L, _, _, a, i, hi⟩ := small_field_factor t.toRingHom
  let y' : B →+* L := a.comp (Algebra.TensorProduct.includeLeft : B →ₐ[ℤ] B ⊗[ℤ] B).toRingHom
  let z' : B →+* L := a.comp (Algebra.TensorProduct.includeRight : B →ₐ[ℤ] B ⊗[ℤ] B).toRingHom
  have hy' (b : B) : i (y' b) = y b := by
    exact (DFunLike.congr_fun hi (b ⊗ₜ[ℤ] 1)).trans (by simp [t])
  have hz' (b : B) : i (z' b) = z b := by
    exact (DFunLike.congr_fun hi (1 ⊗ₜ[ℤ] b)).trans (by simp [t])
  have h' : y'.comp (algebraMap A B) = z'.comp (algebraMap A B) := by
    ext b
    apply i.injective
    change i (y' (algebraMap A B b)) = i (z' (algebraMap A B b))
    rw [hy', hz']
    exact DFunLike.congr_fun h b
  have hd : y' (algebraMap A B d) ≠ 0 := fun h0 => hy (by rw [← hy', h0, map_zero])
  obtain ⟨g,hg⟩ := orbit_small ρ d hfree e hp y' z' h' hd
  have hg' : y.comp (ρ g⁻¹).toRingHom = z := by
    ext b
    rw [RingHom.comp_apply, ← hy', ← hz']
    exact congrArg i (DFunLike.congr_fun hg b)
  exact ⟨g, hg', fun g' h' => inv_injective (free_ring ρ d hfree y hy (h'.trans hg'.symm))⟩

/-- The restriction to the indicated principal open is a finite étale Galois cover. -/
theorem freeLocus : FreeLocusStatement.{u,v,w} := by
  intro A B _ _ _ _ _ _ _ G _ _ ρ d hd hfix hfree
  let e : Shrink.{u} G ≃* G := Shrink.mulEquiv
  have : Finite (Shrink.{u} G) := Finite.of_equiv G e.symm.toEquiv
  obtain ⟨hf, he, hs, hp⟩ := effective ρ d hfree e hd hfix
  refine ⟨hf, he, hs, graph_colimit ρ d hfree e hp, ?_⟩
  intro K _ _ x hx
  refine ⟨exists_lift d x hx, fun y z hy hz => unique_translate ρ d hfree e hp y z
    (hy.trans hz.symm) ?_⟩
  exact fun h => hx ((DFunLike.congr_fun hy d).symm.trans h)

end Langlands.AlgebraicGeometry.AffineFreeLocus
