import Langlands.Ngo.Counting.LatticeAction
import Langlands.Ngo.Counting.FreeQuotientProof
import Langlands.GroupScheme.SchemeActionOfPointLaws
import Langlands.CategoryTheory.GroupoidCardinality.Basic
import WeilConjectures.Mathlib.AlgebraicGeometry.Sites.Fpqc
import WeilConjectures.PointCount
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Descent to lattice quotients and invariance of weighted counts -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.GroupoidCardinality
  Langlands.AlgebraicGeometry.AlgebraicSpace Langlands.AlgebraicGeometry.PointTopology

universe u w

namespace LatticeAction

section Descent

variable {S : Scheme.{u}} {D : GroupScheme S} {W M X Y T : Over S}

private theorem local_ext {R : Sieve T} (hR : R ∈ fppfTopology S T) {x y : T ⟶ Y}
    (h : ∀ ⦃U : Over S⦄ (i : U ⟶ T), R i → i ≫ x = i ≫ y) : x = y := by
  have hs : Presieve.IsSheaf (fppfTopology S) (yoneda.obj Y) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  exact (hs.isSeparated R hR).ext (fun _ i hi => h i hi)

private theorem quotient_surj {a : SchemeAction D X} {π : X ⟶ Y}
    (hπ : IsFppfActionQuotient a ((schemeSheaf S).map π)) :
    CategoryTheory.Presheaf.IsLocallySurjective (fppfTopology S) ((schemeYoneda S).map π) := by
  change Sheaf.IsLocallySurjective ((schemeSheaf S).map π)
  obtain ⟨w, ⟨hc⟩⟩ := hπ
  exact (Sheaf.isLocallySurjective_iff_epi _).mpr (epi_of_isColimit_cofork hc)

/-- Check equality after locally lifting a point of a represented quotient. -/
private theorem quotient_ext {a : SchemeAction D X} {π : X ⟶ Y}
    (hπ : IsFppfActionQuotient a ((schemeSheaf S).map π))
    (y : T ⟶ Y) (f g : T ⟶ M)
    (e : ∀ (V : Over S) (i : V ⟶ T) (x : V ⟶ X), i ≫ y = x ≫ π → i ≫ f = i ≫ g) :
    f = g := by
  apply local_ext ((quotient_surj hπ).imageSieve_mem ⟨y⟩)
  rintro V i ⟨⟨x⟩, hx⟩
  exact e V i x (congrArg ULift.down hx).symm

private theorem invariant {a : SchemeAction D X} {π : X ⟶ Y}
    (hπ : IsFppfActionQuotient a ((schemeSheaf S).map π))
    (d : T ⟶ D.X) (x : T ⟶ X) : a.act d x ≫ π = x ≫ π := by
  have h := (schemeSheaf S).map_injective
    ((Functor.map_comp _ _ _).trans (hπ.choose.trans (Functor.map_comp _ _ _).symm))
  unfold SchemeAction.act
  rw [Category.assoc, h, lift_snd_assoc]

private theorem orbit_cover {a : SchemeAction D X} {π : X ⟶ Y}
    (hπ : IsFppfActionQuotient a ((schemeSheaf S).map π))
    {x y : T ⟶ X} (h : x ≫ π = y ≫ π) :
    ActionQuotientOrbitRelation.orbitSieve a x y ∈ fppfTopology S T :=
  ActionQuotientOrbitRelation.orbitSieve_mem a hπ x y (congrArg ULift.up h)

private theorem product_surj {q : W ⟶ M} {π : X ⟶ Y}
    (hq : CategoryTheory.Presheaf.IsLocallySurjective (fppfTopology S) ((schemeYoneda S).map q))
    (hπ : CategoryTheory.Presheaf.IsLocallySurjective (fppfTopology S) ((schemeYoneda S).map π)) :
    CategoryTheory.Presheaf.IsLocallySurjective (fppfTopology S)
      ((schemeYoneda S).map (q ⊗ₘ π)) := by
  constructor
  rintro T ⟨z⟩
  apply (fppfTopology S).superset_covering ?_ ((fppfTopology S).intersection_covering
    (hq.imageSieve_mem ⟨z ≫ fst M Y⟩) (hπ.imageSieve_mem ⟨z ≫ snd M Y⟩))
  rintro U i ⟨⟨⟨g⟩, hg⟩, ⟨⟨x⟩, hx⟩⟩
  refine ⟨⟨lift g x⟩, ?_⟩
  apply ULift.ext
  change lift g x ≫ (q ⊗ₘ π) = i ≫ z
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, Category.assoc]
    exact congrArg ULift.down hg
  · rw [Category.assoc, tensorHom_snd, lift_snd_assoc, Category.assoc]
    exact congrArg ULift.down hx

/-- An invariant morphism descends uniquely through a locally surjective presentation. -/
private theorem factor {p : W ⟶ M}
    (hp : CategoryTheory.Presheaf.IsLocallySurjective (fppfTopology S) ((schemeYoneda S).map p))
    (f : W ⟶ Y) (hf : ∀ (U : Over S) (x y : U ⟶ W), x ≫ p = y ≫ p → x ≫ f = y ≫ f) :
    ∃! b : M ⟶ Y, p ≫ b = f := by
  let p' := (schemeSheaf S).map p
  have : Sheaf.IsLocallySurjective p' := hp
  have : Epi p' := inferInstance
  have : IsRegularEpi p' := IsRegularEpiCategory.regularEpiOfEpi p'
  have h : ∀ {Z : FppfSheaf S} (x y : Z ⟶ (schemeSheaf S).obj W),
      x ≫ p' = y ≫ p' → x ≫ (schemeSheaf S).map f = y ≫ (schemeSheaf S).map f := by
    intro Z x y hxy
    apply ObjectProperty.hom_ext
    ext T z
    apply ULift.ext
    exact hf T.unop (x.hom.app T z).down (y.hom.app T z).down (congrArg ULift.down
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((sheafToPresheaf (fppfTopology S) (Type (u + 1))).congr_map hxy) T) z))
  let b := EffectiveEpi.desc p' ((schemeSheaf S).map f) h
  have hb : p' ≫ b = (schemeSheaf S).map f := EffectiveEpi.fac _ _ _
  refine ⟨(schemeSheaf S).preimage b, ?_, ?_⟩
  · apply (schemeSheaf S).map_injective
    rw [Functor.map_comp, Functor.map_preimage]
    exact hb
  · intro c hc
    apply (schemeSheaf S).map_injective
    rw [Functor.map_preimage]
    apply (cancel_epi p').mp
    rw [hb, ← hc, Functor.map_comp]

end Descent

section Action

variable {k : Type u} [Field k] {G Q : CommGroupScheme (Spec (.of k))}
  {L : DiscreteSubgroup k G} {q : G.toGrp ⟶ Q.toGrp} {X Y : Over (Spec (.of k))}
  {a : SchemeAction G.toGrp X} {π : X ⟶ Y}

private theorem translate (hπ : IsOrbitQuotient L a π) {T : Over (Spec (.of k))}
    (d : T ⟶ L.D.X) (x : T ⟶ X) : a.act (d ≫ L.incl.hom.hom) x ≫ π = x ≫ π := by
  simpa only [SchemeAction.restrict_act] using invariant hπ d x

/-- The two local lattice translations can be removed independently. -/
private theorem compatible (hq : IsGroupQuotient L q) (hπ : IsOrbitQuotient L a π)
    {T : Over (Spec (.of k))} {g g' : T ⟶ G.X} {x x' : T ⟶ X}
    (hg : g ≫ q.hom.hom = g' ≫ q.hom.hom) (hx : x ≫ π = x' ≫ π) :
    a.act g x ≫ π = a.act g' x' ≫ π := by
  apply local_ext ((fppfTopology _).intersection_covering
    (orbit_cover hq hg) (orbit_cover hπ hx))
  rintro U i ⟨⟨d, hd⟩, ⟨e, he⟩⟩
  rw [SchemeAction.restrict_act] at hd he
  change i ≫ g = (d ≫ L.incl.hom.hom) * (i ≫ g') at hd
  rw [← Category.assoc, ← Category.assoc, a.naturality, a.naturality, hd, he,
    a.act_mul, translate hπ, ← a.act_mul, mul_comm, a.act_mul, translate hπ]

private theorem factor_action (hq : IsGroupQuotient L q) (hπ : IsOrbitQuotient L a π) :
    ∃! b : Q.X ⊗ Y ⟶ Y, (q.hom.hom ⊗ₘ π) ≫ b = a.hom ≫ π := by
  apply factor (product_surj (quotient_surj hq) (quotient_surj hπ))
  intro T z z' h
  have hg := h =≫ fst Q.X Y
  have hx := h =≫ snd Q.X Y
  simp only [Category.assoc, tensorHom_fst, tensorHom_snd] at hg hx
  simp only [← Category.assoc] at hg hx
  simpa only [SchemeAction.act, ← comp_lift, lift_fst_snd, Category.comp_id,
    Category.assoc] using compatible hq hπ hg hx

private theorem factor_iff {b : Q.X ⊗ Y ⟶ Y} :
    (q.hom.hom ⊗ₘ π) ≫ b = a.hom ≫ π ↔
      ∀ (T : Over (Spec (.of k))) (g : T ⟶ G.X) (x : T ⟶ X),
        a.act g x ≫ π = lift (g ≫ q.hom.hom) (x ≫ π) ≫ b := by
  constructor
  · intro h T g x
    have hp : lift g x ≫ (q.hom.hom ⊗ₘ π) = lift (g ≫ q.hom.hom) (x ≫ π) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← hp, Category.assoc, h, SchemeAction.act, Category.assoc]
  · intro h
    have hp : lift (fst G.X X ≫ q.hom.hom) (snd G.X X ≫ π) = q.hom.hom ⊗ₘ π := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, tensorHom_fst]
      · rw [lift_snd, tensorHom_snd]
    simpa only [SchemeAction.act, lift_fst_snd, Category.id_comp, hp] using
      (h _ (fst G.X X) (snd G.X X)).symm

/-- The action equations hold locally on representatives, hence on every test. -/
private theorem descend (hq : IsGroupQuotient L q) (hπ : IsOrbitQuotient L a π) :
    ∃! b : SchemeAction Q.toGrp Y, IsActionMap a b q π := by
  obtain ⟨b, hb, hu⟩ := factor_action hq hπ
  have eq := factor_iff.mp hb
  have hone {T : Over (Spec (.of k))} (y : T ⟶ Y) : lift (1 : T ⟶ Q.X) y ≫ b = y := by
    apply quotient_ext hπ y
    intro V i x hi
    rw [comp_lift_assoc, MonObj.comp_one, hi]
    simpa only [MonObj.one_comp, a.act_one] using (eq V 1 x).symm
  have hmul {T : Over (Spec (.of k))} (r s : T ⟶ Q.X) (y : T ⟶ Y) :
      lift (r * s) y ≫ b = lift r (lift s y ≫ b) ≫ b := by
    apply quotient_ext hq r
    intro V i g hi
    simp only [comp_lift_assoc, MonObj.comp_mul, hi]
    apply quotient_ext hq (i ≫ s)
    intro W j g' hj
    simp only [comp_lift_assoc, MonObj.comp_mul, hj]
    apply quotient_ext hπ (j ≫ i ≫ y)
    intro U l x hl
    simp only [comp_lift_assoc, MonObj.comp_mul, hl]
    rw [← Category.assoc j g, ← Category.assoc l (j ≫ g), ← Category.assoc l g',
      ← MonObj.mul_comp, ← eq, ← eq, ← eq, a.act_mul]
  refine ⟨schemeActionOfPointLaws (H := Q.toGrp) b hone hmul, eq, ?_⟩
  intro c hc
  exact ModObj.ext _ _ (hu c.hom (factor_iff.mpr hc))

end Action
section Points

variable {k : Type u} [Field k] {G Q : CommGroupScheme (Spec (.of k))}
  {L : DiscreteSubgroup k G} {q : G.toGrp ⟶ Q.toGrp} {X Y : Over (Spec (.of k))}
  {a : SchemeAction G.toGrp X} {π : X ⟶ Y}

/-- Any covering sieve on a geometric point contains the identity. -/
private theorem split {R : Sieve (ringTest k (AlgebraicClosure k))}
    (hR : R ∈ fppfTopology _ _) : R (𝟙 _) := by
  unfold ringTest at R hR
  let T := Over.mk (Spec.algebraMap k (AlgebraicClosure k))
  obtain ⟨t⟩ : Nonempty T.left := inferInstanceAs (Nonempty (Spec (.of (AlgebraicClosure k))))
  obtain ⟨Z, g, hg, -, hlfp, z, -⟩ := Scheme.exists_flat_mem_of_mem_fppfTopology_over hR t
  have : JacobsonSpace (Over.mk (Spec.algebraMap k (AlgebraicClosure k))).left :=
    inferInstanceAs (JacobsonSpace (Spec (.of (AlgebraicClosure k))))
  have : JacobsonSpace Z.left := LocallyOfFiniteType.jacobsonSpace g.left
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (Z := Set.univ) ⟨z, trivial⟩
    isClosed_univ.isLocallyClosed
  change IsClosed {x} at hx
  let s : T ⟶ Z := Over.homMk (pointOfClosedPoint g.left x hx) (by
    rw [← Over.w g, pointOfClosedPoint_comp_assoc])
  have hs : s ≫ g = 𝟙 T := Over.OverMorphism.ext (pointOfClosedPoint_comp g.left x hx)
  exact hs ▸ R.downward_closed hg s

private theorem onto (hπ : IsOrbitQuotient L a π) :
    Function.Surjective (geometricMap k π) := by
  intro y
  unfold RingPoint at y
  obtain ⟨⟨x⟩, hx⟩ := split ((quotient_surj hπ).imageSieve_mem ⟨y⟩)
  exact ⟨x, (congrArg ULift.down hx).trans (Category.id_comp y)⟩

private theorem orbit (hπ : IsOrbitQuotient L a π)
    {x y : RingPoint k X (AlgebraicClosure k)} (h : geometricMap k π x = geometricMap k π y) :
    ∃ d : ringTest k (AlgebraicClosure k) ⟶ L.D.X, a.act (d ≫ L.incl.hom.hom) x = y := by
  unfold RingPoint at x y
  obtain ⟨d, hd⟩ := split (orbit_cover hπ h.symm)
  exact ⟨d, by simpa only [Category.id_comp, SchemeAction.restrict_act] using hd.symm⟩

private theorem kernel_iff (hq : IsGroupQuotient L q) (g : geometricPoints k G) :
    geometricHom k G Q q g = 1 ↔ g ∈ L.points := by
  have h1 := map_one (geometricHom k G Q q)
  constructor
  · intro hg
    obtain ⟨d, hd⟩ := orbit hq (x := (1 : geometricPoints k G)) (y := g) (h1.trans hg.symm)
    change ((d ≫ L.incl.hom.hom) : geometricPoints k G) * 1 = g at hd
    rw [mul_one] at hd
    exact ⟨d, hd⟩
  · rintro ⟨d, rfl⟩
    have h := translate hq d (1 : geometricPoints k G)
    change (((d ≫ L.incl.hom.hom) : geometricPoints k G) * 1) ≫ q.hom.hom = _ at h
    rw [mul_one] at h
    exact h.trans h1

variable [Finite k]

/-- A point of the lattice is defined over the finite residue field of its image. -/
private theorem defined_over_finite (L : DiscreteSubgroup k G)
    (d : ringTest k (AlgebraicClosure k) ⟶ L.D.X) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K), Finite K ∧
      ∃ (i : ringTest k (AlgebraicClosure k) ⟶ ringTest k K) (e : ringTest k K ⟶ L.D.X),
        i ≫ e = d := by
  have := L.étale
  have : DiscreteTopology L.D.X.left := by
    have hs : _root_.IsDiscrete (Set.univ : Set (Spec (.of k))) := isDiscrete_univ_iff.mpr inferInstance
    exact isDiscrete_univ_iff.mp (L.D.X.hom.isDiscrete_preimage hs)
  let E := Scheme.SpecToEquivOfField (AlgebraicClosure k) L.D.X.left
  obtain ⟨⟨x, φ⟩, hφ⟩ := E.symm.surjective d.left
  change Spec.map φ ≫ L.D.X.left.fromSpecResidueField x = d.left at hφ
  let K := L.D.X.left.residueField x
  let := (L.D.X.hom.residueFieldAlgebraMap x).toAlgebra
  have := L.D.X.hom.finite_residueField_of_isClosed x isClosed_singleton
  have h : L.D.X.left.fromSpecResidueField x ≫ L.D.X.hom = (ringTest k K).hom :=
    (L.D.X.hom.specMap_residueFieldAlgebraMap x).symm
  refine ⟨K, inferInstance, inferInstance, Module.finite_of_finite k,
    Over.homMk (Spec.map φ) ?_, Over.homMk _ h, Over.OverMorphism.ext hφ⟩
  rw [← h]
  exact (Category.assoc (Spec.map φ) _ _).symm.trans
    ((congrArg (· ≫ L.D.X.hom) hφ).trans (Over.w d))

open ActionStabilizer in
omit [Finite k] in
/-- A compact open contains the images of all elements fixing the given point. -/
private theorem compact_open (ha : HasQuasiCompactGeometricStabilizers k G a)
    (x : RingPoint k X (AlgebraicClosure k)) :
    ∃ V : G.X.left.Opens, IsCompact (V : Set G.X.left) ∧
      ∀ g : ringTest k (AlgebraicClosure k) ⟶ G.X, a.act g x = x → ∀ t, g.left t ∈ V := by
  unfold RingPoint at x
  let p := (stabProj a).left
  let s := pullback.fst p x.left ≫ (stabGroup a).left
  have : QuasiCompact (pullback.snd p x.left) := ha x
  have : CompactSpace (ringTest k (AlgebraicClosure k)).left :=
    inferInstanceAs (CompactSpace (Spec (.of (AlgebraicClosure k))))
  have := QuasiCompact.compactSpace_of_compactSpace (pullback.snd p x.left)
  obtain ⟨V, hc, ho, hs, -⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between
    (isCompact_range s.continuous) isOpen_univ (Set.subset_univ _)
  refine ⟨⟨V, ho⟩, hc, fun g hg t => hs ?_⟩
  let y := stabLift a g x hg
  have hy : y.left ≫ p = 𝟙 _ ≫ x.left := by
    rw [Category.id_comp]
    exact congrArg CommaMorphism.left (stabLift_stabProj a g x hg)
  let z := pullback.lift y.left (𝟙 _) hy
  have hz : z ≫ s = g.left := by
    unfold z s
    rw [pullback.lift_fst_assoc]
    exact congrArg CommaMorphism.left (stabLift_stabGroup a g x hg)
  exact ⟨z t, congrArg (fun f => f t) hz⟩

variable [LocallyOfFiniteType G.X.hom]

/-- If all powers of a finite-field point land in one compact open, the point has
finite order. The open need not be a subgroup. -/
private theorem finite_order {K : Type u} [Field K] [Algebra k K] [Finite K]
    (p : ringTest k K ⟶ G.X) (V : G.X.left.Opens) (hV : IsCompact (V : Set G.X.left))
    (h : ∀ n : ℕ, ∀ t, (p ^ n).left t ∈ V) : IsOfFinOrder p := by
  have : CompactSpace V.toScheme := isCompact_iff_compactSpace.mp hV
  have := (V.ι ≫ G.X.hom).finite_fieldPoints K
  let j : (V.ι ≫ G.X.hom).fieldPoints K → (ringTest k K ⟶ G.X) := fun x =>
    Over.homMk (x.val ≫ V.ι) ((Category.assoc _ _ _).trans x.property)
  apply finite_powers.mp
  apply (Set.finite_range j).subset
  intro y hy
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff y p).mp hy
  let f : Spec (.of K) ⟶ G.X.left := (p ^ n).left
  have hs : Set.range f ⊆ Set.range V.ι := by
    rw [V.range_ι]
    rintro _ ⟨t, rfl⟩
    exact h n t
  let v := IsOpenImmersion.lift V.ι f hs
  have hv : v ≫ V.ι = f := IsOpenImmersion.lift_fac _ _ _
  refine ⟨⟨v, ?_⟩, Over.OverMorphism.ext hv⟩
  rw [← Category.assoc, hv]
  exact Over.w (p ^ n)

private theorem torsion (ha : HasQuasiCompactGeometricStabilizers k G a)
    (x : RingPoint k X (AlgebraicClosure k)) (g : geometricPoints k G)
    (hg : g ∈ L.points) (hx : a.act g x = x) : IsOfFinOrder g := by
  obtain ⟨d, hd⟩ := hg
  obtain ⟨K, _, _, hK, i, e, he⟩ := defined_over_finite L d
  let p := e ≫ L.incl.hom.hom
  have hi : i ≫ p = g := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ L.incl.hom.hom) he).trans hd)
  have heq (n : ℕ) : i ≫ p ^ n = g ^ n := by rw [MonObj.comp_pow, hi]; rfl
  obtain ⟨V, hV, hs⟩ := compact_open ha x
  let := geometricAction k G a
  change g • x = x at hx
  have h : IsOfFinOrder p := by
    apply finite_order p V hV
    intro n t
    have hfix : a.act (g ^ n) x = x := by
      change g ^ n • x = x
      induction n with
      | zero => rw [pow_zero, one_smul]
      | succ n ih => rw [pow_succ, mul_smul, hx, ih]
    rw [← heq] at hfix
    let t₀ : (ringTest k (AlgebraicClosure k)).left :=
      (default : Spec (.of (AlgebraicClosure k)))
    have ht : t = i.left t₀ := Subsingleton.elim (α := Spec (.of K)) _ _
    rw [ht]
    exact hs (i ≫ p ^ n) hfix t₀
  obtain ⟨n, hn, hpow⟩ := h.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← heq, hpow, MonObj.comp_one]; rfl⟩

private theorem free (ha : HasQuasiCompactGeometricStabilizers k G a)
    (x : RingPoint k X (AlgebraicClosure k)) (g : geometricPoints k G)
    (hg : g ∈ L.points) (hx : a.act g x = x) : g = 1 := by
  obtain ⟨n, hn, hpow⟩ := (torsion ha x g hg hx).exists_pow_eq_one
  let j := affinePointsTarget L.D L.incl (CommAlgCat.of k (AlgebraicClosure k))
  have := L.mono
  have inj : Function.Injective j := fun _ _ h => (cancel_mono L.incl.hom.hom).mp h
  obtain ⟨d, hd⟩ := hg
  change j d = g at hd
  have h : d ^ n = 1 ^ n := by
    apply inj
    rw [map_pow, hd, hpow, one_pow, map_one]
  have := L.torsionFree
  have hd1 := eq_of_pow_eq_pow_of_commute hn.ne' (Commute.one_right d) h
  exact hd.symm.trans ((congrArg j hd1).trans (map_one j))

private theorem fibres (hq : IsGroupQuotient L q)
    (ha : HasQuasiCompactGeometricStabilizers k G a) (hπ : IsOrbitQuotient L a π) :
    letI := geometricAction k G a
    ∀ x y, geometricMap k π x = geometricMap k π y →
      ∃! g : geometricPoints k G, geometricHom k G Q q g = 1 ∧ g • x = y := by
  let := geometricAction k G a
  intro x y h
  obtain ⟨d, hd⟩ := orbit hπ h
  let g : geometricPoints k G := d ≫ L.incl.hom.hom
  have hg : geometricHom k G Q q g = 1 := (kernel_iff hq g).mpr ⟨d, rfl⟩
  change g • x = y at hd
  refine ⟨g, ⟨hg, hd⟩, ?_⟩
  rintro g' ⟨hg', he⟩
  apply Eq.symm
  apply inv_mul_eq_one.mp
  apply free (L := L) ha x
  · rw [← kernel_iff hq, map_mul, map_inv, hg, hg', inv_one, one_mul]
  · change (g⁻¹ * g') • x = x
    rw [mul_smul, he, ← hd, inv_smul_smul]

end Points
end LatticeAction

open LatticeAction

/-- Lattice quotients carry the unique descended action and preserve twisted weighted counts. -/
theorem latticeAction : LatticeActionStatement.{u, w} := by
  intro k _ _ G Q _ _ L q hq X Y _ a π ha hπ
  obtain ⟨b, hb, hu⟩ := descend hq hπ
  refine ⟨b, hb, hu, ?_⟩
  let := geometricAction k G a
  let := geometricAction k Q b
  let F := ringTestMap k (FiniteField.geometricFrobenius k (AlgebraicClosure k)).toAlgHom
  obtain ⟨e, he, hf, -⟩ := freeQuotient.{u, u, u, u, w}
    (geometricPoints k G) (RingPoint k X (AlgebraicClosure k))
    (geometricFrobeniusOnPoints k G.toGrp) (pointFrobenius k X) (geometricAction_frobenius k G a)
    (geometricPoints k Q) (RingPoint k Y (AlgebraicClosure k))
    (geometricFrobeniusOnPoints k Q.toGrp) (pointFrobenius k Y) (geometricAction_frobenius k Q b)
    (geometricHom k G Q q) (geometricMap k π) (onto hq) (onto hπ)
    (fun g => Category.assoc F g q.hom.hom) (fun x => Category.assoc F x π)
    (fun g x => hb _ g x) (fibres hq ha hπ)
  exact ⟨e, he, hf, fun hQ => ⟨hQ.of_equivalence e, fun _ _ _ v => weightedCard_pullback e hQ v⟩⟩

end Langlands.Ngo.Counting
