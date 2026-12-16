import Langlands.AlgebraicGeometry.JetLoci
import Langlands.AlgebraicGeometry.Picard.AmpleSectionExactDimensionProof
import Langlands.AnthropicFLT.Theorems.Thm_Ideal_height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType
import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.LocalRing
import WeilConjectures.AlgebraicGeometry.GenericFlatness
import WeilConjectures.AlgebraicGeometry.Sites.SupportDimension
import WeilConjectures.RingTheory.FiniteTypeDomainDimensionTrdeg
import Mathlib.RingTheory.Nullstellensatz

/-! # Codimension of polynomial jet images with affine-plane fibres -/

noncomputable section

open AlgebraicGeometry CategoryTheory Topology Module
open Langlands.AlgebraicGeometry (schemeCodim)
open scoped ENat Classical

namespace Langlands.AffineJet

universe u v

section Planes

open MvPolynomial

variable {k I L : Type*} [Field k]

private theorem point_eq (x : I → k) :
    (pointToPoint (k := k) x).asIdeal = RingHom.ker (eval x) := by
  ext p
  exact mem_vanishingIdeal_singleton_iff x p

private theorem point_inj : Function.Injective (pointToPoint (k := k) (K := k) (σ := I)) := by
  intro x y h
  funext i
  have hx : X i - C (x i) ∈ (pointToPoint (k := k) x).asIdeal := by
    rw [point_eq, RingHom.mem_ker]
    simp
  rw [h, point_eq, RingHom.mem_ker] at hx
  simpa using (sub_eq_zero.mp (by simpa only [map_sub, eval_X, eval_C] using hx : y i - x i = 0)).symm

private theorem rational_of_closed [IsAlgClosed k] [Finite I]
    (x : PrimeSpectrum (MvPolynomial I k)) (hx : IsClosed ({x} : Set _)) :
    ∃ z : I → k, x = pointToPoint z := by
  obtain ⟨z, hz⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mp hx)
  exact ⟨z, PrimeSpectrum.ext hz⟩

private theorem comap_point (g : L → MvPolynomial I k) (x : I → k) :
    PrimeSpectrum.comap (aeval (R := k) g).toRingHom (pointToPoint x) =
      pointToPoint (fun i => eval x (g i)) := by
  apply PrimeSpectrum.ext
  rw [PrimeSpectrum.comap_asIdeal, point_eq, point_eq]
  ext p
  change eval x (aeval (R := k) g p) = 0 ↔ eval (fun i => eval x (g i)) p = 0
  rw [aeval_eq_bind₁]
  exact iff_of_eq (congrArg (· = 0) (aeval_bind₁ (R := k) x g p))

private theorem affine_polys [Finite I] (a : L → k) (F : (I → k) →ₗ[k] (L → k)) :
    ∃ g : L → MvPolynomial I k, ∀ x : I → k, (fun i => eval x (g i)) = a + F x := by
  let := Fintype.ofFinite I
  refine ⟨fun i => C (a i) + ∑ j, X j * C (F (Pi.basisFun k I j) i), fun x => ?_⟩
  funext i
  have he := congrArg (fun v => F v i) ((Pi.basisFun k I).sum_repr x)
  simp only [map_sum, Pi.basisFun_repr, map_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at he
  simp only [map_add, eval_C, map_sum, map_mul, eval_X, Pi.add_apply, he]

/-- Realize a translated plane as the closed image of affine space via a split parametrization. -/
private theorem plane [IsAlgClosed k] [Finite I] (a : I → k) (V : Submodule k (I → k)) :
    ∃ S : Set (PrimeSpectrum (MvPolynomial I k)), IsClosed S ∧
      topologicalKrullDim S = (finrank k V : WithBot ℕ∞) ∧
      ∀ x : I → k, pointToPoint x ∈ S ↔ x - a ∈ V := by
  let b := (finBasis k V).equivFun.symm
  let F := V.subtype.comp b.toLinearMap
  obtain ⟨G, hG⟩ := F.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (V.subtype_injective.comp b.injective))
  obtain ⟨g, hg⟩ := affine_polys a F
  obtain ⟨r, hr⟩ := affine_polys (-G a) G
  have hs : Function.Surjective (aeval (R := k) g).toRingHom := by
    intro p
    refine ⟨aeval (R := k) r p, MvPolynomial.funext fun x => ?_⟩
    change aeval (R := k) x (aeval (R := k) g (aeval (R := k) r p)) = aeval x p
    rw [aeval_eq_bind₁ g, aeval_bind₁, aeval_eq_eval x, hg x,
      aeval_eq_bind₁ r, aeval_bind₁, aeval_eq_eval (a + F x), hr]
    have he : G (F x) = x := DFunLike.congr_fun hG x
    simp [he]
  have h := PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _ hs
  refine ⟨_, h.isClosed_range, ?_, fun x => ?_⟩
  · rw [← h.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq,
      PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]
    simp
  · constructor
    · rintro ⟨p, hp⟩
      have hc : IsClosed ({p} : Set _) := by
        apply (show p ∈ closedPoints _ ↔ IsClosed {p} from Iff.rfl).mp
        rw [← h.preimage_closedPoints]
        change IsClosed ({PrimeSpectrum.comap _ p} : Set _)
        rw [hp, PrimeSpectrum.isClosed_singleton_iff_isMaximal]
        exact inferInstanceAs (vanishingIdeal k {x}).IsMaximal
      obtain ⟨y, rfl⟩ := rational_of_closed p hc
      rw [comap_point, hg] at hp
      rw [← point_inj hp, add_sub_cancel_left]
      exact (b y).property
    · intro hx
      refine ⟨pointToPoint (b.symm ⟨x - a, hx⟩), ?_⟩
      rw [comap_point, hg]
      congr 1
      change a + (b (b.symm ⟨x - a, hx⟩)).val = x
      rw [b.apply_symm_apply]
      exact add_sub_cancel _ _

private theorem eq_closed_of_agree {X : Type*} [TopologicalSpace X] [JacobsonSpace X]
    {S T : Set X} (hS : IsLocallyClosed S) (hT : IsClosed T)
    (h : ∀ x : X, IsClosed ({x} : Set X) → (x ∈ S ↔ x ∈ T)) : S = T := by
  have he : S ∩ closedPoints X = T ∩ closedPoints X := by
    ext x
    exact and_congr_left (h x)
  have hc : closure S = T := by
    rw [← JacobsonSpace.closure_inter_closedPoints_eq_closure hS, he,
      JacobsonSpace.closure_inter_closedPoints_eq_closure hT.isLocallyClosed, hT.closure_eq]
  refine Set.Subset.antisymm (hc ▸ subset_closure) ?_
  rintro x hx
  have hu : IsOpen (coborder S) := isLocallyClosed_iff_isOpen_coborder.mp hS
  by_contra hxs
  have hne : (T ∩ (coborder S)ᶜ).Nonempty :=
    ⟨x, hx, fun hco => hxs (mem_coborder_iff_imp.mp hco (hc.symm ▸ hx))⟩
  obtain ⟨y, ⟨hyt, hyn⟩, hy⟩ := nonempty_inter_closedPoints hne
    (hT.inter hu.isClosed_compl).isLocallyClosed
  exact hyn (subset_coborder ((h y hy).mpr hyt))

variable {J : Type*} {N : ℕ}

private theorem dim_of_planes [IsAlgClosed k] [Finite J]
    (S : Set (PrimeSpectrum (MvPolynomial (J × Fin N) k)))
    (hS : IsLocallyClosed S) (hne : S.Nonempty) (e : ℕ)
    (hp : UnionOfPlanes e {z : J × Fin N → k | pointToPoint z ∈ S}) :
    topologicalKrullDim S = (e : WithBot ℕ∞) := by
  obtain ⟨T, hT, he, hmem⟩ := hp
  choose P hc hd hm using fun t : (J × Fin N → k) × Submodule k (J × Fin N → k) =>
    plane t.1 t.2
  have hclosed := hT.isClosed_biUnion (f := P) fun i _ => hc i
  have hEq : S = ⋃ t ∈ T, P t := by
    apply eq_closed_of_agree hS hclosed
    intro x hx
    obtain ⟨z, rfl⟩ := rational_of_closed x hx
    simpa only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, hm] using hmem z
  rw [hEq] at hne ⊢
  apply le_antisymm
  · apply topologicalKrullDim_le_of_forall_exists_specializes hclosed
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
    refine ⟨x, specializes_rfl, ?_⟩
    have hsub := (hc i).closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hxi)
    exact (IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le.trans_eq
      ((hd i).trans (by rw [he i hi]))
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨i, hi, _⟩ := Set.mem_iUnion₂.mp hx
    rw [← he i hi, ← hd i]
    have hsub : P i ⊆ ⋃ t ∈ T, P t := fun _ h => Set.mem_iUnion₂.mpr ⟨i, hi, h⟩
    exact (IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le

private theorem jet_point (x : J × Fin N → k) : point (RingHom.id k) x =
    (pointToPoint (k := k) x : PrimeSpectrum (MvPolynomial (J × Fin N) k)) := by
  apply PrimeSpectrum.ext
  exact (point_eq x).symm

private theorem jet_fibre [IsAlgClosed k] [Finite J] (e : ℕ)
    (f : J → MvPolynomial J (PowerSeries k)) (Z : Set (space k J N))
    (hZ : IsLocallyClosed Z)
    (h : ∀ y : J × Fin N → k, UnionOfPlanes e
      {z | point (RingHom.id k) z ∈ Z ∧ evalJet N f z = y})
    (p : space k J N) (hp : IsClosed ({p} : Set _))
    (hne : (Z ∩ jetMorphism N f ⁻¹' {p}).Nonempty) :
    topologicalKrullDim (Z ∩ jetMorphism N f ⁻¹' {p} : Set (space k J N)) =
      (e : WithBot ℕ∞) := by
  refine dim_of_planes _ (hZ.inter (hp.preimage (jetMorphism N f).continuous).isLocallyClosed)
    hne e ?_
  obtain ⟨y, hy⟩ := rational_of_closed (k := k) (I := J × Fin N) p hp
  subst p
  convert h y using 1
  ext z
  simp only [Set.mem_ofPred_eq, jet_point]
  change (pointToPoint z ∈ Z ∧ PrimeSpectrum.comap (aeval (R := k) (jetPolynomials N f)).toRingHom
    (pointToPoint z) = pointToPoint y) ↔ _
  rw [comap_point, point_inj.eq_iff]
  rfl

end Planes

section Dimension

private theorem closed_stalk (k : Type*) [Field k] {B : Type u} [CommRing B]
    [IsDomain B] [Algebra k B] [Algebra.FiniteType k B] {X : Scheme.{u}}
    (i : X ⟶ Spec (.of B)) [IsOpenImmersion i] (x : X) (hx : IsClosed ({x} : Set X)) :
    ringKrullDim (X.presheaf.stalk x) = ringKrullDim B := by
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
  have hy : IsClosed ({i x} : Set (Spec (.of B))) := i.closedPoints_subset_preimage_closedPoints hx
  have hm := (PrimeSpectrum.isClosed_singleton_iff_isMaximal (i x)).mp hy
  obtain ⟨d, hd, _, hloc⟩ := finiteType_domain_ringKrullDim_eq_trdeg (k := k) (S := B)
  rw [ringKrullDim_stalk_eq_coheight, ← coheight_eq_of_isOpenImmersion i,
    ← idealHeight_eq_coheight, hd]
  have h := hloc (i x).asIdeal
  rwa [IsLocalization.AtPrime.ringKrullDim_eq_height (i x).asIdeal] at h

/-- At a closed point of maximal stalk dimension in a closed fibre, the flat local
dimension formula computes the dimension of the source. -/
private theorem flat_dim (k : Type*) [Field k] {A B : Type u} [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [Algebra k A] [Algebra k B]
    [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    {X : Scheme.{u}} [Nonempty X] [IsLocallyNoetherian X]
    (i : X ⟶ Spec (.of B)) [IsOpenImmersion i]
    (g : X ⟶ Spec (.of A)) [AlgebraicGeometry.Flat g] [LocallyOfFiniteType g] [QuasiCompact g]
    (e : ℕ) (hf : ∀ y, IsClosed ({y} : Set (Spec (.of A))) →
      (g ⁻¹' {y}).Nonempty → topologicalKrullDim (g ⁻¹' {y} : Set X) = (e : WithBot ℕ∞)) :
    ringKrullDim B = ringKrullDim A + (e : WithBot ℕ∞) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace g
  obtain ⟨x₀, -, hx₀⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := X))
    isOpen_univ.isLocallyClosed
  let y := g x₀
  have hy : IsClosed ({y} : Set (Spec (.of A))) := g.closedPoints_subset_preimage_closedPoints hx₀
  have hd : topologicalKrullDim (g.fiber y) = (e : WithBot ℕ∞) :=
    ((g.fiberHomeo y).isHomeomorph.topologicalKrullDim_eq _).trans (hf y hy ⟨x₀, rfl⟩)
  obtain ⟨z, hz, hdim⟩ := Langlands.AlgebraicGeometry.Picard.exists_closedPoint_stalk_dim_eq
    (g.fiber y) e hd
  have hcl : IsClosedEmbedding (g.fiberι y) :=
    ⟨(g.fiberι y).isEmbedding, by rw [g.range_fiberι]; exact hy.preimage g.continuous⟩
  have hx : IsClosed ({g.fiberι y z} : Set X) := by
    simpa using hcl.isClosedMap _ hz
  have hxy : g (g.fiberι y z) = y := (g.fiberHomeo y z).2
  have hd' : ∀ (x : X), ∀ (t : Spec (.of A)), ∀ (w : g.fiber t),
      g.fiberι t w = x → g x = t → ringKrullDim ((g.fiber t).presheaf.stalk w) =
        ringKrullDim ((g.fiber (g x)).presheaf.stalk (g.asFiber x)) := by
    rintro x _ w hw rfl
    have : w = g.asFiber x := (g.fiberι _).isEmbedding.injective (hw.trans (g.fiberι_asFiber x).symm)
    rw [this]
  rw [← closed_stalk k i _ hx, ringKrullDim_stalk_eq_add_ringKrullDim_stalk_fiber_of_flat g,
    ← hd' _ y z rfl hxy, hdim, hxy]
  exact congrArg (· + (e : WithBot ℕ∞)) (closed_stalk k (𝟙 (Spec (.of A))) y hy)

/-- Restricting over the flat open preserves the entire fibre at each point of that open. -/
private theorem generic_dim (k : Type*) [Field k] {A B : Type u} [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [Algebra k A] [Algebra k B]
    [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    {X : Scheme.{u}} [IsLocallyNoetherian X]
    (i : X ⟶ Spec (.of B)) [IsOpenImmersion i]
    (g : X ⟶ Spec (.of A)) [LocallyOfFiniteType g] [QuasiCompact g]
    (hg : DenseRange g)
    (e : ℕ) (hf : ∀ y, IsClosed ({y} : Set (Spec (.of A))) →
      (g ⁻¹' {y}).Nonempty → topologicalKrullDim (g ⁻¹' {y} : Set X) = (e : WithBot ℕ∞)) :
    ringKrullDim B = ringKrullDim A + (e : WithBot ℕ∞) := by
  obtain ⟨U, hU, hflat⟩ := exists_nonempty_open_flat_restrict g
  obtain ⟨x, hx⟩ := hg.exists_mem_open U.isOpen hU
  let V := g ⁻¹ᵁ U
  have : Nonempty V.toScheme := ⟨⟨x, hx⟩⟩
  have : AlgebraicGeometry.Flat (V.ι ≫ g) := by
    rw [← morphismRestrict_ι]
    infer_instance
  apply flat_dim k (V.ι ≫ i) (V.ι ≫ g) e
  rintro y hy ⟨t, ht⟩
  change g (V.ι t) = y at ht
  subst y
  have heq : V.ι '' ((V.ι ≫ g) ⁻¹' {g (V.ι t)}) = g ⁻¹' {g (V.ι t)} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      have hzV : z ∈ V := by
        change g z = g (V.ι t) at hz
        change g z ∈ U
        rw [hz]
        exact t.2
      exact ⟨⟨z, hzV⟩, hz, rfl⟩
  rw [(V.ι.isOpenEmbedding.isEmbedding.homeomorphImage _).isHomeomorph.topologicalKrullDim_eq,
    heq]
  exact hf _ hy ⟨V.ι t, rfl⟩

private theorem has_generic {X : Scheme.{u}} {Z : Set X} (hZ : IsLocallyClosed Z)
    (hir : IsIrreducible Z) : ∃ p ∈ Z, closure {p} = closure Z := by
  obtain ⟨z, hz⟩ := hir.nonempty
  have hg := hir.closure.isGenericPoint_genericPoint isClosed_closure
  refine ⟨_, ?_, hg⟩
  apply mem_coborder_iff_imp.mp _ hg.mem
  exact (hg.mem_open_set_iff (isLocallyClosed_iff_isOpen_coborder.mp hZ)).mpr
    ⟨z, subset_closure hz, subset_coborder hz⟩

private theorem codim_at {X : Scheme.{u}} {Z : Set X} {p : X}
    (hp : p ∈ Z) (hg : ∀ z ∈ Z, p ⤳ z) : schemeCodim Z = Order.coheight p := by
  unfold schemeCodim
  exact le_antisymm (iInf₂_le p hp) (le_iInf₂ fun z hz => Order.coheight_anti (hg z hz))

open scoped QuotientGroup
variable {R : Type u} [CommRing R]

private def embed (p : Spec (.of R)) : Spec (.of (R ⧸ p.asIdeal)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk p.asIdeal))

private instance (p : Spec (.of R)) : IsClosedImmersion (embed p) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

private theorem range_embed (p : Spec (.of R)) : Set.range (embed p) = closure {p} := by
  change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk p.asIdeal)) =
    closure ({p} : Set (PrimeSpectrum R))
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  exact (PrimeSpectrum.closure_singleton p).symm

private theorem map_closure (φ : R →+* R) (p : Spec (.of R)) :
    let F := Spec.map (CommRingCat.ofHom φ)
    ∃ g : Spec (.of (R ⧸ p.asIdeal)) ⟶ Spec (.of (R ⧸ (F p).asIdeal)),
      g ≫ embed (F p) = embed p ≫ F := by
  let F := Spec.map (CommRingCat.ofHom φ)
  have hle : (F p).asIdeal ≤ Ideal.comap φ p.asIdeal := le_rfl
  refine ⟨Spec.map (CommRingCat.ofHom (Ideal.quotientMap p.asIdeal φ hle)), ?_⟩
  unfold embed
  rw [← Spec.map_comp, ← Spec.map_comp]
  rfl

private theorem transfer_dim {X Y S : Scheme.{u}} (j : X ⟶ S) (i : Y ⟶ S)
    [IsClosedImmersion i] (g : X ⟶ Y) (F : S ⟶ S) (hcomm : g ≫ i = j ≫ F)
    {Z : Set S} (hj : Set.range j = Z) (hemb : IsEmbedding j)
    (e : ℕ) (hf : ∀ y, IsClosed ({y} : Set S) → (Z ∩ F ⁻¹' {y}).Nonempty →
      topologicalKrullDim (Z ∩ F ⁻¹' {y} : Set S) = (e : WithBot ℕ∞))
    (y : Y) (hy : IsClosed ({y} : Set Y)) (hne : (g ⁻¹' {y}).Nonempty) :
    topologicalKrullDim (g ⁻¹' {y} : Set X) = (e : WithBot ℕ∞) := by
  have h : ∀ x, i (g x) = F (j x) := fun x => congrArg (fun a : X ⟶ S => a x) hcomm
  have heq : j '' (g ⁻¹' {y}) = Z ∩ F ⁻¹' {i y} := by
    rw [← hj]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, (h x).symm.trans (congrArg i (show g x = y from hx))⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, i.isClosedEmbedding.injective ((h x).trans hx), rfl⟩
  rw [(hemb.homeomorphImage _).isHomeomorph.topologicalKrullDim_eq, heq]
  apply hf
  · simpa using i.isClosedEmbedding.isClosedMap _ hy
  · rw [← heq]
    exact hne.image j

/-- Realize the locus as an open of its reduced closure and map it to the reduced
closure of the image. -/
private theorem quotient_dim (k : Type*) [Field k] [Algebra k R] [Algebra.FiniteType k R]
    (φ : R →+* R) [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom φ))]
    {Z : Set (Spec (.of R))} (hZ : IsLocallyClosed Z) (p : Spec (.of R)) (hp : p ∈ Z)
    (hg : closure {p} = closure Z) (e : ℕ) :
    let F := Spec.map (CommRingCat.ofHom φ)
    (∀ y, IsClosed ({y} : Set (Spec (.of R))) → (Z ∩ F ⁻¹' {y}).Nonempty →
      topologicalKrullDim (Z ∩ F ⁻¹' {y} : Set (Spec (.of R))) = (e : WithBot ℕ∞)) →
    ringKrullDim (R ⧸ p.asIdeal) = ringKrullDim (R ⧸ (F p).asIdeal) + (e : WithBot ℕ∞) := by
  intro F hf
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  let W : (Spec (.of R)).Opens := ⟨coborder Z, isLocallyClosed_iff_isOpen_coborder.mp hZ⟩
  let U := embed p ⁻¹ᵁ W
  let j := U.ι ≫ embed p
  have hj : Set.range j = Z := by
    change Set.range (embed p ∘ U.ι) = Z
    rw [Set.range_comp, Scheme.Opens.range_ι]
    change embed p '' (embed p ⁻¹' coborder Z) = Z
    rw [Set.image_preimage_eq_inter_range, range_embed, hg, coborder_inter_closure]
  obtain ⟨g₀, hg₀⟩ := map_closure φ p
  let g := U.ι ≫ g₀
  have hc : g ≫ embed (F p) = j ≫ F := by
    dsimp only [g, j, F]
    rw [Category.assoc, hg₀, Category.assoc]
  have : LocallyOfFiniteType (g ≫ embed (F p)) := by rw [hc]; infer_instance
  have := locallyOfFiniteType_of_comp g (embed (F p))
  have hd : DenseRange g := by
    obtain ⟨x, hx⟩ : p ∈ Set.range j := hj.symm ▸ hp
    intro y
    apply closure_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self x))
    rw [← specializes_iff_mem_closure, ← (embed (F p)).isClosedEmbedding.isInducing.specializes_iff]
    have h : embed (F p) (g x) = F (j x) :=
      congrArg (fun a : U.toScheme ⟶ Spec (.of R) => a x) hc
    rw [h, hx, specializes_iff_mem_closure, ← range_embed]
    exact Set.mem_range_self y
  have : (p.asIdeal : Ideal R).IsPrime := p.isPrime
  have : ((F p).asIdeal : Ideal R).IsPrime := (F p).isPrime
  apply generic_dim k U.ι g hd e
  exact transfer_dim j (embed (F p)) g F hc hj
    ((embed p).isClosedEmbedding.isEmbedding.comp U.ι.isOpenEmbedding.isEmbedding) e hf

private theorem coheight_eq_add (k : Type*) [Field k] [Algebra k R] [Algebra.FiniteType k R]
    [IsDomain R] (p q : Spec (.of R)) (e : ℕ)
    (hd : ringKrullDim (R ⧸ p.asIdeal) = ringKrullDim (R ⧸ q.asIdeal) + (e : WithBot ℕ∞)) :
    Order.coheight q = Order.coheight p + (e : ℕ∞) := by
  have : (p.asIdeal : Ideal R).IsPrime := p.isPrime
  have : (q.asIdeal : Ideal R).IsPrime := q.isPrime
  have h := (Ideal.height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType k
    (q.asIdeal : Ideal R)).trans
    (Ideal.height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType k
      (p.asIdeal : Ideal R)).symm
  obtain ⟨d, hq, -⟩ := finiteType_domain_ringKrullDim_eq_trdeg (k := k) (S := R ⧸ q.asIdeal)
  rw [hd, hq, add_comm (d : WithBot ℕ∞), ← add_assoc, ← WithBot.coe_natCast,
    ← WithBot.coe_natCast, ← WithBot.coe_add, ← WithBot.coe_add, ← WithBot.coe_add,
    WithBot.coe_inj] at h
  rw [← idealHeight_eq_coheight, ← idealHeight_eq_coheight]
  exact ENat.add_left_injective_of_ne_top (ENat.natCast_ne_top d) h

private theorem affine_image (k : Type*) [Field k] [Algebra k R] [Algebra.FiniteType k R]
    [IsDomain R] (φ : R →ₐ[k] R) {Z : Set (Spec (.of R))} (hZ : IsLocallyClosed Z)
    (hir : IsIrreducible Z) (e : ℕ) :
    let F := Spec.map (CommRingCat.ofHom φ.toRingHom)
    (∀ y, IsClosed ({y} : Set (Spec (.of R))) → (Z ∩ F ⁻¹' {y}).Nonempty →
      topologicalKrullDim (Z ∩ F ⁻¹' {y} : Set (Spec (.of R))) = (e : WithBot ℕ∞)) →
    IsConstructible (F '' Z) ∧ IsIrreducible (F '' Z) ∧
      schemeCodim (F '' Z) = schemeCodim Z + (e : ℕ∞) := by
  intro F hf
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have : LocallyOfFiniteType F := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    change RingHom.FiniteType φ.toRingHom
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap k R)
    have heq : φ.toRingHom.comp (algebraMap k R) = algebraMap k R := φ.comp_algebraMap
    rw [heq, RingHom.finiteType_algebraMap]
    infer_instance
  refine ⟨F.isConstructible_image ?_, hir.image _ F.continuous.continuousOn, ?_⟩
  · obtain ⟨U, C, ho, hc, rfl⟩ := hZ
    exact ((TopologicalSpace.NoetherianSpace.isCompact U).isConstructible ho).inter
      (.of_compl ((TopologicalSpace.NoetherianSpace.isCompact _).isConstructible hc.isOpen_compl))
  obtain ⟨p, hp, hg⟩ := has_generic hZ hir
  have hs : ∀ z ∈ Z, p ⤳ z := by
    intro z hz
    rw [specializes_iff_mem_closure, hg]
    exact subset_closure hz
  have hs' : ∀ y ∈ F '' Z, F p ⤳ y := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hs z hz).map F.continuous
  rw [codim_at hp hs, codim_at (Set.mem_image_of_mem F hp) hs']
  exact coheight_eq_add k p (F p) e (quotient_dim k φ.toRingHom hZ p hp hg e hf)

end Dimension

/-- Codimension of the image of an irreducible locally closed jet locus with
rational fibres finite unions of affine planes of the prescribed dimension. -/
theorem jetImageCodimension : JetImageCodimensionStatement.{u,v} := by
  intro k J _ _ _ N e f Z hZ hir hf
  exact affine_image k (MvPolynomial.aeval (R := k) (jetPolynomials N f)) hZ hir e
    (jet_fibre e f Z hZ hf)

end Langlands.AffineJet
