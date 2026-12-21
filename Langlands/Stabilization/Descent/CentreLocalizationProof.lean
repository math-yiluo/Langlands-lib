import Langlands.Stabilization.Descent.CentreLocalization
import Langlands.Topology.ComplexCharacterExtension
import Langlands.Cohomology.Profinite.CrossedHomomorphisms
import Langlands.Galois.AbsoluteGeometricFrobeniusDensityProof

/-! # Comparison of localization kernels via a permutation lattice -/

noncomputable section

namespace Langlands.Stabilization.Descent

open CategoryTheory Coefficient ProfiniteCohomology Galois GaloisCohomology

namespace CentreLocalization

private abbrev C := Additive ℂˣ

section Lattices

variable {G X M ι : Type} [Group G] [AddCommGroup X] [AddCommGroup M]
  {p : X →ₗ[ℤ] M} (b : Module.Basis ι ℤ (LinearMap.ker p))

/-- Assigning values on the basis of the kernel defines a character there,
which extends to the ambient module by divisibility. -/
private theorem extend (t : ι → C) : ∃ a : X →ₗ[ℤ] C, ∀ i, a (b i) = t i := by
  let : DivisibleBy (Additive ℂˣ) ℕ := Langlands.Topology.complexUnitsDivisibleByNat
  let : DivisibleBy (Additive ℂˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  obtain ⟨a, ha⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).extension_property
    (LinearMap.ker p).subtype (Submodule.subtype_injective _) (b.constr ℤ t)
  exact ⟨a, fun i => (LinearMap.congr_fun ha (b i)).trans (b.constr_basis ℤ t i)⟩

private theorem descend (hs : Function.Surjective p) (a : X →ₗ[ℤ] C)
    (ha : ∀ i, a (b i) = 0) : ∃ c : M →ₗ[ℤ] C, ∀ x, c (p x) = a x := by
  have h : a.comp (LinearMap.ker p).subtype = 0 := b.ext ha
  have hk : LinearMap.ker p ≤ LinearMap.ker a := fun x hx => LinearMap.congr_fun h ⟨x, hx⟩
  exact ⟨(p.liftOfSurjective hs) ⟨a, hk⟩, fun _ => p.equivOfSurjective_apply hs hk⟩

variable (ρ : Representation ℤ G X) (hb : ∀ g i, ∃ j, ρ g (b i) = (b j : X))

include hb in
/-- The trace of an extension of a pointwise root gives an invariant extension. -/
private theorem invariantExtension [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (ho : IsOpen (ρ.ker : Set G)) (a : X →ₗ[ℤ] C)
    (ha : ∀ g i, a (ρ g (b i)) = a (b i)) :
    ∃ u : X →ₗ[ℤ] C, (∀ g x, u (ρ g x) = u x) ∧ ∀ i, u (b i) = a (b i) := by
  classical
  let : Finite (G ⧸ ρ.ker) := ρ.ker.quotient_finite_of_isOpen ho
  let := Fintype.ofFinite (G ⧸ ρ.ker)
  let : DivisibleBy C ℕ := Langlands.Topology.complexUnitsDivisibleByNat
  let d := Fintype.card (G ⧸ ρ.ker)
  let r : C → C := fun z => DivisibleBy.div z d
  obtain ⟨v, hv⟩ := extend b (fun i => r (a (b i)))
  let τ := QuotientGroup.lift ρ.ker ρ (le_refl _)
  refine ⟨∑ q, v.comp (τ q), ?_, ?_⟩
  · intro g x
    simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    refine Fintype.sum_equiv (Equiv.mulRight (QuotientGroup.mk g)) _ _ fun q => ?_
    change v (τ q (ρ g x)) = v (τ (q * QuotientGroup.mk g) x)
    rw [map_mul]
    rfl
  · intro i
    have e (q : G ⧸ ρ.ker) : v (τ q (b i)) = r (a (b i)) := by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      change v (ρ g (b i)) = _
      obtain ⟨j, hj⟩ := hb g i
      rw [hj, hv, ← hj, ha]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, e, Finset.sum_const, Finset.card_univ]
    exact DivisibleBy.div_cancel _ Fintype.card_ne_zero

include hb in
private theorem descendBoundary [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (ho : IsOpen (ρ.ker : Set G)) (hs : Function.Surjective p) (z : G → M →ₗ[ℤ] C)
    (a : X →ₗ[ℤ] C) (ha : ∀ g x, z g (p x) = a (ρ g⁻¹ x) - a x) :
    ∃ c : M →ₗ[ℤ] C, ∀ g x, z g (p x) = c (p (ρ g⁻¹ x)) - c (p x) := by
  have he (g : G) (i : ι) : a (ρ g (b i)) = a (b i) := by
    have e := ha g⁻¹ (b i)
    rw [LinearMap.mem_ker.mp (b i).property, map_zero, inv_inv] at e
    exact sub_eq_zero.mp e.symm
  obtain ⟨u, hu, hu'⟩ := invariantExtension b ρ hb ho a he
  obtain ⟨c, hc⟩ := descend b hs (a - u) (fun i => sub_eq_zero.mpr (hu' i).symm)
  refine ⟨c, fun g x => ?_⟩
  rw [ha, hc, hc, LinearMap.sub_apply, LinearMap.sub_apply, hu, sub_sub_sub_cancel_right]

private theorem undo (g : G) (x : X) : ρ g⁻¹ (ρ g x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

include hb in
/-- A character-valued cocycle trivial on the stabilizers restricts to
a coboundary on the permutation lattice. -/
private theorem orbitBoundary (z : G → X →ₗ[ℤ] C)
    (hz : ∀ g h x, z (g * h) x = z g x + z h (ρ g⁻¹ x))
    (hfix : ∀ g i, ρ g (b i) = (b i : X) → z g (b i) = 0) :
    ∃ a : X →ₗ[ℤ] C, ∀ g i, z g (b i) = a (ρ g⁻¹ (b i)) - a (b i) := by
  classical
  let orbit (x : X) := Set.range fun g => ρ g x
  let r (x : X) := Classical.epsilon (orbit x)
  have hr (x : X) : ∃ k, ρ k x = r x :=
    Classical.epsilon_spec (show ∃ y, orbit x y from ⟨_, 1, rfl⟩)
  have hr' (g : G) (x : X) : r (ρ g x) = r x := by
    apply congrArg (fun s : Set X => Classical.epsilon s)
    ext y
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨h * g, by simp only [map_mul, Module.End.mul_apply]⟩
    · rintro ⟨h, rfl⟩
      exact ⟨h * g⁻¹, by simp only [map_mul, Module.End.mul_apply, undo]⟩
  choose k hk using hr
  obtain ⟨a, ha⟩ := extend b (fun i => z (k (b i)) (r (b i)))
  have ha' (i : ι) (h : G) (hh : ρ h (b i) = r (b i)) : a (b i) = z h (r (b i)) := by
    let x := (b i : X)
    have e : ρ (k x * h⁻¹) (r x) = r x := by
      rw [map_mul, Module.End.mul_apply, ← show ρ h x = r x from hh, undo, hk]
      exact hh.symm
    have e' : ρ (k x * h⁻¹)⁻¹ (r x) = r x := by
      simpa only [e] using undo ρ (k x * h⁻¹) (r x)
    have h0 : z (k x * h⁻¹) (r x) = 0 := by
      obtain ⟨j, hj⟩ := hb h i
      have hj' : r x = (b j : X) := hh.symm.trans hj
      rw [hj'] at e ⊢
      exact hfix _ j e
    have h1 := hz (k x * h⁻¹) h (r x)
    rw [inv_mul_cancel_right, h0, zero_add, e'] at h1
    exact (ha i).trans h1
  refine ⟨a, fun g i => ?_⟩
  obtain ⟨j, hj⟩ := hb g⁻¹ i
  have eq : ρ (k (b i) * g) (b j) = r (b j) := by
    rw [← hj, hr', map_mul, Module.End.mul_apply, ← Module.End.mul_apply (ρ g),
      ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply, hk]
  have er : r (b j) = r (b i) := by rw [← hj, hr']
  have eu : ρ (k (b i))⁻¹ (r (b i)) = (b i : X) := by
    simpa only [hk] using undo ρ (k (b i)) (b i)
  rw [hj, ha' j _ eq, er, hz, eu, ha, add_sub_cancel_left]

end Lattices

section Cohomology

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (A : Rep ℤ G) [IsSmoothRep A]

private abbrev pull (φ : H →ₜ* G) :=
  ProfiniteCohomology.map (A := A) φ (𝟙 (Rep.res (φ : H →* G) A)) 1

private theorem classResZero (φ : H →ₜ* G) (z : cocycles A 1) :
    (ProfiniteCohomology.map φ (𝟙 (Rep.res (φ : H →* G) A)) 1).hom
      ((cohomologyπ A 1).hom z) = 0 ↔
      ∃ a : A, ∀ h, cocycleOneApplyG A z (φ h) = A.ρ (φ h) a - a := by
  rw [cohomologyπ_map_apply, cohomologyπ_one_eq_zero_iff]
  simp only [cocycleOneApplyG, cocyclesMap, iCycles_cyclesMap_apply]
  rfl

private theorem locallyConstantValue (z : cocycles A 1) :
    IsLocallyConstant (cocycleOneApplyG A z) :=
  (((cochains A).iCycles 1).hom z).2.comp_continuous
    (show Continuous (fun g : G => fun _ : Fin 1 => g) from continuous_pi fun _ => continuous_id)

private theorem adjust (z : cocycles A 1) (a : A) :
    ∃ y : cocycles A 1, (cohomologyπ A 1).hom y = (cohomologyπ A 1).hom z ∧
      ∀ g, cocycleOneApplyG A y g = cocycleOneApplyG A z g - (A.ρ g a - a) := by
  have hl : IsLocallyConstant (fun g => A.ρ g a - a) :=
    (isLocallyConstant_apply A a).comp (fun x => x - a)
  obtain ⟨w, hw⟩ := exists_cocycles_one_of_crossedHom A _ hl (by
    intro g h
    rw [map_mul, Module.End.mul_apply, map_sub]
    abel)
  have h0 := (cohomologyπ_one_eq_zero_iff A w).mpr ⟨a, hw⟩
  refine ⟨z - w, by rw [map_sub, h0, sub_zero], fun g => ?_⟩
  unfold cocycleOneApplyG
  rw [map_sub]
  exact congrArg (fun t => cocycleOneApplyG A z g - t) (hw g)

variable {A} {B : Rep ℤ G} [IsSmoothRep B] (f : A ⟶ B)

private abbrev image (z : cocycles A 1) : cocycles B 1 :=
  (HomologicalComplex.cyclesMap (coeffCochainsMap f) 1).hom z

private theorem imageClass (z : cocycles A 1) :
    (coeffMap f 1).hom ((cohomologyπ A 1).hom z) = (cohomologyπ B 1).hom (image f z) :=
  congrArg (fun u => u.hom z) (cohomologyπ_coeffMap f 1)

private theorem imageValue (z : cocycles A 1) (g : G) :
    cocycleOneApplyG B (image f z) g =
      f.hom (cocycleOneApplyG A z g) := by
  simp only [cocycleOneApplyG, image, iCycles_cyclesMap_apply]
  rfl

private theorem liftClass (hi : Function.Injective f.hom)
    (z : cocycles B 1) (hz : ∀ g, ∃ a : A, f.hom a = cocycleOneApplyG B z g) :
    ∃ x : cohomology A 1, (coeffMap f 1).hom x = (cohomologyπ B 1).hom z := by
  choose a ha using hz
  have hl : IsLocallyConstant a := by
    have he : a = Function.invFun f.hom ∘ cocycleOneApplyG B z := by
      funext g
      rw [Function.comp_apply, ← ha, Function.leftInverse_invFun hi]
    rw [he]
    exact (locallyConstantValue B z).comp _
  have hm (g h : G) : a (g * h) = a g + A.ρ g (a h) := by
    apply hi
    rw [ha, cocycleOneApplyG_mul, map_add, ha, ← ha h]
    exact congrArg (fun t => cocycleOneApplyG B z g + t)
      (LinearMap.congr_fun (f.hom.isIntertwining' g) (a h)).symm
  obtain ⟨y, hy⟩ := exists_cocycles_one_of_crossedHom A _ hl hm
  refine ⟨(cohomologyπ A 1).hom y, ?_⟩
  rw [imageClass]
  apply congrArg (cohomologyπ B 1).hom
  apply iCycles_injective (cochains B) 1
  apply Subtype.ext
  funext x
  rw [fin_one_eq_const x]
  exact (imageValue f y (x 0)).trans ((congrArg f.hom (hy _)).trans (ha _))

end Cohomology

section Density

variable {F X : Type} [Field F] [NumberField F] [AddCommGroup X]
  (ρ : Representation ℤ Gal(AlgebraicClosure F/F) X)
  (ho : IsOpen (ρ.ker : Set Gal(AlgebraicClosure F/F)))

/-- Local triviality forces vanishing on a fixed vector even after conjugating
an element of a decomposition group. -/
private theorem conjugateVanishing {G : Type} [Group G] (τ : Representation ℤ G X)
    (z : G → X →ₗ[ℤ] C) (hz : ∀ g h x, z (g * h) x = z g x + z h (τ g⁻¹ x))
    (s d : G) (a : X →ₗ[ℤ] C) (ha : ∀ x, z d x = a (τ d⁻¹ x) - a x)
    (x : X) (hx : τ (s * d * s⁻¹) x = x) : z (s * d * s⁻¹) x = 0 := by
  let y := s * d * s⁻¹
  have ey : τ y⁻¹ x = x := by simpa only [show τ y x = x from hx] using undo τ y x
  have ed : τ d⁻¹ (τ s⁻¹ x) = τ s⁻¹ x := by
    have eq : d⁻¹ * s⁻¹ = s⁻¹ * y⁻¹ := by simp [y, mul_assoc]
    rw [← Module.End.mul_apply, ← map_mul, eq, map_mul, Module.End.mul_apply, ey]
  have he : y * s = s * d := inv_mul_cancel_right _ _
  have e := hz y s x
  rw [he, hz, ha, ed, sub_self, add_zero, ey] at e
  exact add_right_cancel (e.symm.trans (zero_add _).symm)

private abbrev value [IsSmoothRep (centreRep ρ)] (z : cocycles (centreRep ρ) 1) :
    Gal(AlgebraicClosure F/F) → X →ₗ[ℤ] C := cocycleOneApplyG (centreRep ρ) z

include ho in
private theorem fixedVanishing [IsSmoothRep (centreRep ρ)] (z : cocycles (centreRep ρ) 1)
    (hz : (cohomologyπ _ 1).hom z ∈ absoluteSha (PlaceEmbeddings.standard F) (centreRep ρ) 1)
    (g : Gal(AlgebraicClosure F/F)) (x : X) (hx : ρ g x = x) :
    value ρ z g x = 0 := by
  let Z : Gal(AlgebraicClosure F/F) → X →ₗ[ℤ] C := cocycleOneApplyG (centreRep ρ) z
  have hZ (u v : Gal(AlgebraicClosure F/F)) (w : X) :
      Z (u * v) w = Z u w + Z v (ρ u⁻¹ w) :=
    LinearMap.congr_fun (cocycleOneApplyG_mul (centreRep ρ) z u v) w
  have hl : IsLocallyConstant Z := locallyConstantValue (centreRep ρ) z
  let U := (fun y => y * g⁻¹) ⁻¹' (ρ.ker : Set Gal(AlgebraicClosure F/F))
  have hu : IsOpen U := ho.preimage (continuous_id.mul continuous_const)
  have hg : g ∈ U := show g * g⁻¹ ∈ ρ.ker by simp
  obtain ⟨y, ⟨v, t, s, _, _, hy⟩, hyu, hzy⟩ :=
    (GaloisRepresentation.absoluteGeometricFrobeniusDensity F ∅).exists_mem_open
      (hu.inter (hl.isOpen_fiber (Z g))) ⟨g, hg, rfl⟩
  let y' : Gal(AlgebraicClosure F/F) := y
  let s' : Gal(AlgebraicClosure F/F) := s
  let d := decompositionHom (v.adicCompletion F) ((PlaceEmbeddings.standard F).finite v) t
  have hy' : y' = s' * d * s'⁻¹ := by
    have hd : d = Field.absoluteGaloisGroup.map (NumberField.FinitePlace.embedding v) t :=
      PlaceEmbeddings.decompositionHom_standard_finite v t
    exact hy.trans (congrArg (fun a : Gal(AlgebraicClosure F/F) => s' * a * s'⁻¹) hd.symm)
  have eρ : ρ y' = ρ g := by
    have eq : ρ (y' * g⁻¹) = 1 := hyu
    rw [← inv_mul_cancel_right y' g, map_mul, eq, one_mul]
  have ey : ρ y' x = x := by rw [eρ, hx]
  have hloc := ((mem_absoluteSha _ _).mp hz).1 v
  unfold localCohomologyMap at hloc
  obtain ⟨a, ha⟩ := (classResZero _ _ _).mp hloc
  change Z g x = 0
  rw [← show Z y' = Z g from hzy, hy']
  rw [hy'] at ey
  exact conjugateVanishing ρ Z hZ s' d a (fun w => LinearMap.congr_fun (ha t) w) x ey

end Density

section Comparison

variable {F X M ι : Type} [Field F] [AddCommGroup X] [AddCommGroup M]
  (ρ : Representation ℤ Gal(AlgebraicClosure F/F) X)
  (σ : Representation ℤ Gal(AlgebraicClosure F/F) M)
  [IsSmoothRep (centreRep ρ)] [IsSmoothRep (centreRep σ)]
  (ho : IsOpen (ρ.ker : Set Gal(AlgebraicClosure F/F)))
  (p : X →ₗ[ℤ] M) (hp : ∀ g x, p (ρ g x) = σ g (p x)) (hs : Function.Surjective p)
  (b : Module.Basis ι ℤ (LinearMap.ker p)) (hb : ∀ g i, ∃ j, ρ g (b i) = (b j : X))

include hs hb ho in
/-- Test the coboundary condition after pulling back by any continuous map
from a compact group. This applies globally and at each place. -/
private theorem boundaryIff {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] (φ : H →ₜ* Gal(AlgebraicClosure F/F)) (z : cocycles (centreRep σ) 1) :
    (∃ a : centreRep ρ, ∀ h,
      cocycleOneApplyG (centreRep ρ) (image (dualCharacterMap ρ σ p hp) z) (φ h) =
        (centreRep ρ).ρ (φ h) a - a) ↔
    ∃ c : centreRep σ, ∀ h, cocycleOneApplyG (centreRep σ) z (φ h) =
      (centreRep σ).ρ (φ h) c - c := by
  constructor
  · rintro ⟨a, ha⟩
    let τ : Representation ℤ H X := ρ.comp (φ : H →* _)
    have ht : IsOpen (τ.ker : Set H) := ho.preimage φ.continuous
    let a' : X →ₗ[ℤ] C := a
    have hz (h : H) (x : X) : value σ z (φ h) (p x) =
        a' (τ h⁻¹ x) - a' x := by
      have e := ha h
      rw [imageValue] at e
      change _ = a' (ρ (φ h⁻¹) x) - a' x
      rw [map_inv]
      exact LinearMap.congr_fun e x
    obtain ⟨c, hc⟩ := descendBoundary b τ (fun h => hb (φ h)) ht hs (fun h => value σ z (φ h)) a' hz
    refine ⟨c, fun h => LinearMap.ext fun m => ?_⟩
    obtain ⟨x, rfl⟩ := hs m
    have e := hc h x
    change value σ z (φ h) (p x) = c (p (ρ (φ h⁻¹) x)) - c (p x) at e
    rw [map_inv, hp] at e
    exact e
  · rintro ⟨c, hc⟩
    let f := dualCharacterMap ρ σ p hp
    refine ⟨f.hom c, fun h => ?_⟩
    rw [imageValue, hc, map_sub]
    exact congrArg (fun u => u - f.hom c) (LinearMap.congr_fun (f.hom.isIntertwining' (φ h)) c)

include hs hb ho in
private theorem injective [NumberField F] :
    Function.Injective (coeffMap (dualCharacterMap ρ σ p hp) 1).hom := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨z, rfl⟩ := homologyπ_surjective (cochains (centreRep σ)) 1 x
  change (coeffMap _ 1).hom ((cohomologyπ _ 1).hom z) = 0 at hx
  rw [imageClass, cohomologyπ_one_eq_zero_iff] at hx
  exact (cohomologyπ_one_eq_zero_iff _ z).mpr
    ((boundaryIff ρ σ ho p hp hs b hb (.id _) z).mp hx)

include hs hb ho in
private theorem localIff {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] (φ : H →ₜ* Gal(AlgebraicClosure F/F)) (x : cohomology (centreRep σ) 1) :
    (pull (centreRep ρ) φ).hom
      ((coeffMap (dualCharacterMap ρ σ p hp) 1).hom x) = 0 ↔
    (pull (centreRep σ) φ).hom x = 0 := by
  obtain ⟨z, rfl⟩ := homologyπ_surjective (cochains (centreRep σ)) 1 x
  have e := imageClass (dualCharacterMap ρ σ p hp) z
  exact (congrArg (fun t => (pull (centreRep ρ) φ).hom t = 0) e).to_iff.trans
      ((classResZero (centreRep ρ) φ (image (dualCharacterMap ρ σ p hp) z)).trans ((boundaryIff ρ σ ho p hp hs b hb φ z).trans
        (classResZero (centreRep σ) φ z).symm))

include hs hb ho in
private theorem shaIff [NumberField F] (x : cohomology (centreRep σ) 1) :
    (coeffMap (dualCharacterMap ρ σ p hp) 1).hom x ∈
        absoluteSha (PlaceEmbeddings.standard F) (centreRep ρ) 1 ↔
      x ∈ absoluteSha (PlaceEmbeddings.standard F) (centreRep σ) 1 := by
  rw [mem_absoluteSha, mem_absoluteSha]
  refine and_congr (forall_congr' fun v => ?_) (forall_congr' fun w => forall_congr' fun _ => ?_)
  · let : CharZero (v.adicCompletion F) :=
      charZero_of_injective_algebraMap (algebraMap F (v.adicCompletion F)).injective
    let : CompactSpace Gal(AlgebraicClosure (v.adicCompletion F)/v.adicCompletion F) :=
      compactSpace_absoluteGaloisGroup (v.adicCompletion F)
    exact localIff ρ σ ho p hp hs b hb
      (decompositionHom (v.adicCompletion F) ((PlaceEmbeddings.standard F).finite v)) x
  · let : CharZero w.Completion :=
      charZero_of_injective_algebraMap (algebraMap F w.Completion).injective
    let : CompactSpace Gal(AlgebraicClosure w.Completion/w.Completion) :=
      compactSpace_absoluteGaloisGroup w.Completion
    exact localIff ρ σ ho p hp hs b hb
      (decompositionHom w.Completion ((PlaceEmbeddings.standard F).infinite w)) x

include hs hb ho in
/-- Subtract a single coboundary to make the cocycle vanish on the entire
permutation lattice. The corrected cocycle then takes values in the centre. -/
private theorem shaLift [NumberField F] (y : cohomology (centreRep ρ) 1)
    (hy : y ∈ absoluteSha (PlaceEmbeddings.standard F) (centreRep ρ) 1) :
    ∃ x : cohomology (centreRep σ) 1, (coeffMap (dualCharacterMap ρ σ p hp) 1).hom x = y := by
  obtain ⟨z, rfl⟩ := homologyπ_surjective (cochains (centreRep ρ)) 1 y
  obtain ⟨a, ha⟩ := orbitBoundary b ρ hb (value ρ z)
    (fun g h x => LinearMap.congr_fun (cocycleOneApplyG_mul (centreRep ρ) z g h) x)
    (fun g i => fixedVanishing ρ ho z hy g (b i))
  obtain ⟨w, hw, hw'⟩ := adjust (centreRep ρ) z a
  have hv (g) (i) : value ρ w g (b i) = 0 := by
    have e : value ρ w g (b i) = value ρ z g (b i) - (a (ρ g⁻¹ (b i)) - a (b i)) :=
      LinearMap.congr_fun (hw' g) (b i)
    rw [e, ha, sub_self]
  have hi : Function.Injective (dualCharacterMap ρ σ p hp).hom := by
    intro c d h
    refine LinearMap.ext fun m => ?_
    obtain ⟨x, rfl⟩ := hs m
    exact LinearMap.congr_fun h x
  change ∃ x, (coeffMap (dualCharacterMap ρ σ p hp) 1).hom x = (cohomologyπ _ 1).hom z
  rw [← hw]
  apply liftClass _ hi
  intro g
  obtain ⟨c, hc⟩ := descend b hs (value ρ w g) (hv g)
  exact ⟨c, LinearMap.ext hc⟩

end Comparison

end CentreLocalization

/-- The natural degree-one map induces an isomorphism of localization kernels
for a quotient of character modules by a permutation lattice. -/
theorem centreLocalization : CentreLocalizationStatement := by
  intro F X M _ _ _ _ ρ σ hρ hσ p hp hs ι _ b hb
  let := centreRep_smooth ρ hρ
  let := centreRep_smooth σ hσ
  let f := (coeffMap (dualCharacterMap ρ σ p hp) 1).hom.toAddMonoidHom
  have he (x : cohomology (centreRep σ) 1) : f x ∈ kerOne ρ hρ ↔ x ∈ kerOne σ hσ :=
    CentreLocalization.shaIff ρ σ hρ p hp hs b hb x
  let u : kerOne σ hσ →+ kerOne ρ hρ :=
    (f.comp (kerOne σ hσ).subtype).codRestrict (kerOne ρ hρ) (fun x => (he x).mpr x.property)
  have hi : Function.Injective u := fun x y h => Subtype.ext
    (CentreLocalization.injective ρ σ hρ p hp hs b hb (congrArg Subtype.val h))
  have hu : Function.Surjective u := by
    intro y
    obtain ⟨x, hx⟩ := CentreLocalization.shaLift ρ σ hρ p hp hs b hb y.val y.property
    have hm : f x ∈ kerOne ρ hρ := (show f x = y.val from hx).symm ▸ y.property
    exact ⟨⟨x, (he x).mp hm⟩, Subtype.ext hx⟩
  exact ⟨AddEquiv.ofBijective u ⟨hi, hu⟩, fun _ => rfl⟩

end Langlands.Stabilization.Descent
