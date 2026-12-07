import Langlands.Cohomology.ArtinComparison.ProperGAGASectionMap
import Langlands.Cohomology.ArtinComparison.ProperFiniteLocallyFreeGAGA

/-! # Fibres of the algebraization -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology
open scoped TensorProduct

namespace Langlands.Cohomology.ArtinComparison

/-! ### Linear algebra -/

section LinearAlgebra

/-- A linear map sending a spanning family to a basis is bijective. -/
theorem bijective_of_span_of_basis {K M N : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) {ι : Type*} (v : ι → M)
    (hv : ⊤ ≤ Submodule.span K (Set.range v)) (hli : LinearIndependent K (f ∘ v))
    (hsp : ⊤ ≤ Submodule.span K (Set.range (f ∘ v))) : Function.Bijective f := by
  let bN := Module.Basis.mk hli hsp
  let g : N →ₗ[K] M := bN.constr K v
  have hgf : g ∘ₗ f = LinearMap.id := by
    refine LinearMap.ext_on_range (top_le_iff.mp hv) fun k => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    have : f (v k) = bN k := (Module.Basis.mk_apply hli hsp k).symm
    rw [this]
    exact bN.constr_basis K v k
  refine ⟨fun x y hxy => ?_, ?_⟩
  · have := congrArg g hxy
    simpa only [← LinearMap.comp_apply, hgf, LinearMap.id_apply] using this
  · rw [← LinearMap.range_eq_top]
    refine top_le_iff.mp (hsp.trans (Submodule.span_le.mpr ?_))
    rintro _ ⟨k, rfl⟩
    exact ⟨v k, rfl⟩

variable {O M : Type*} [CommRing O] [CommRing M] (φ : O →+* M) (ev : O →+* ℂ) (c : ℂ →+* O)
  {ι : Type*} [Fintype ι] (b : ι → M)

/-- If `b` is a basis of an algebra `M` over `O`, and `ev : O → ℂ` has the section `c`, the
classes of `b` form a complex basis of the fibre `M ⧸ (ker ev) M`. -/
theorem fibre_basis_of_basis (hc : ∀ z, ev (c z) = z)
    (hb : letI := φ.toAlgebra; LinearIndependent O b ∧ ⊤ ≤ Submodule.span O (Set.range b)) :
    letI := ((Ideal.Quotient.mk (Ideal.map φ (RingHom.ker ev))).comp (φ.comp c)).toAlgebra
    LinearIndependent ℂ (fun k => Ideal.Quotient.mk (Ideal.map φ (RingHom.ker ev)) (b k)) ∧
      ⊤ ≤ Submodule.span ℂ
        (Set.range fun k => Ideal.Quotient.mk (Ideal.map φ (RingHom.ker ev)) (b k)) := by
  let := φ.toAlgebra
  set I := Ideal.map φ (RingHom.ker ev)
  let := ((Ideal.Quotient.mk I).comp (φ.comp c)).toAlgebra
  let bb := Module.Basis.mk hb.1 hb.2
  have hbb : ∀ k, bb k = b k := Module.Basis.mk_apply hb.1 hb.2
  let J : Ideal M :=
    { carrier := {x | ∀ k, bb.repr x k ∈ RingHom.ker ev}
      add_mem' := fun {x y} hx hy k => by simpa using add_mem (hx k) (hy k)
      zero_mem' := fun k => by simp
      smul_mem' := fun y x hx k => by
        show bb.repr (y * x) k ∈ _
        rw [← bb.sum_repr x, Finset.mul_sum]
        simp only [mul_smul_comm, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
          Finsupp.smul_apply, smul_eq_mul]
        exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (hx l) }
  have hIJ : I ≤ J := by
    rw [Ideal.map_le_iff_le_comap]
    intro z hz k
    show bb.repr (φ z) k ∈ _
    have : φ z = z • (1 : M) := by rw [Algebra.smul_def, mul_one]; rfl
    rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ hz
  have hmk : ∀ (z : ℂ) (m : M), z • Ideal.Quotient.mk I m = Ideal.Quotient.mk I (c z • m) := by
    intro z m
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    rfl
  refine ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg k
    simp only [hmk, ← map_sum] at hg
    rw [Ideal.Quotient.eq_zero_iff_mem] at hg
    have h := hIJ hg k
    have hsum : (∑ i, c (g i) • b i) = ∑ i, c (g i) • bb i := by simp only [hbb]
    rw [hsum, bb.repr_sum_self] at h
    simpa [hc] using h
  · rintro q -
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [← bb.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    have : Ideal.Quotient.mk I (bb.repr x k • bb k) =
        ev (bb.repr x k) • Ideal.Quotient.mk I (b k) := by
      rw [hmk, hbb, Ideal.Quotient.eq, ← sub_smul, Algebra.smul_def]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (by simp [hc]))
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))

end LinearAlgebra

/-! ### Stalks and fibres of an analytic algebra with a frame -/

section AnalyticFrame

variable {R : Over (Spec (.of ℂ))} {A : (complexPoints R).Sheaf CommRingCat}
variable (s : complexHolomorphicSheaf R ⟶ A)

theorem complexHolomorphic_germ_restrict {r : complexPoints R} {W W' : Opens (complexPoints R)}
    (i : W' ⟶ W) (hr : r ∈ W') (a : complexHolomorphicSections R W) :
    (complexHolomorphicPresheaf R).germ W' r hr (complexHolomorphicRestrict i a) =
      (complexHolomorphicPresheaf R).germ W r (i.le hr) a :=
  TopCat.Presheaf.germ_res_apply (complexHolomorphicPresheaf R) i r hr a

theorem analyticAlgebraStalkScalar_germ {r : complexPoints R} {W : Opens (complexPoints R)}
    (hr : r ∈ W) (a : complexHolomorphicSections R W) :
    analyticAlgebraStalkScalar s r ((complexHolomorphicPresheaf R).germ W r hr a) =
      A.presheaf.germ W r hr (s.hom.app (op W) a) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply W r hr s.hom a

/-- The germs of a frame of an analytic algebra form a basis of the stalk over the stalk of
holomorphic functions. -/
theorem IsAnalyticAlgebraFrame.stalk_basis {V : Opens (complexPoints R)} {d : ℕ}
    {e : Fin d → A.presheaf.obj (op V)} (he : IsAnalyticAlgebraFrame s e) {r : complexPoints R}
    (hr : r ∈ V) :
    letI := (analyticAlgebraStalkScalar s r).hom.toAlgebra
    LinearIndependent ((complexHolomorphicPresheaf R).stalk r)
        (fun k => A.presheaf.germ V r hr (e k)) ∧
      ⊤ ≤ Submodule.span ((complexHolomorphicPresheaf R).stalk r)
        (Set.range fun k => A.presheaf.germ V r hr (e k)) := by
  let := (analyticAlgebraStalkScalar s r).hom.toAlgebra
  have hsmul : ∀ (W : Opens (complexPoints R)) (hrW : r ∈ W) (a : complexHolomorphicSections R W)
      (x : A.presheaf.stalk r), (complexHolomorphicPresheaf R).germ W r hrW a • x =
        A.presheaf.germ W r hrW (s.hom.app (op W) a) * x := by
    intro W hrW a x
    rw [Algebra.smul_def]
    congr 1
    exact analyticAlgebraStalkScalar_germ s hrW a
  have hlc : ∀ (W : Opens (complexPoints R)) (hrW : r ∈ W) (i : W ⟶ V)
      (a : Fin d → complexHolomorphicSections R W),
      A.presheaf.germ W r hrW (analyticSectionLinearCombination s i e a) =
        ∑ k, (complexHolomorphicPresheaf R).germ W r hrW (a k) • A.presheaf.germ V r hr (e k) := by
    intro W hrW i a
    simp only [analyticSectionLinearCombination, map_sum, map_mul, hsmul,
      TopCat.Presheaf.germ_res_apply]
  refine ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg k
    have hrep : ∀ k, ∃ W ≤ V, ∃ (m : r ∈ W) (a : complexHolomorphicSections R W),
        (complexHolomorphicPresheaf R).germ W r m a = g k := fun k =>
      TopCat.Presheaf.exists_le_germ_eq _ (g k) hr
    choose Wk hWk hrk a ha using hrep
    let W : Opens (complexPoints R) := Finset.univ.inf Wk
    have hWW : ∀ k, W ≤ Wk k := fun k => Finset.inf_le (Finset.mem_univ k)
    have hrW : r ∈ W := Finset.inf_induction (p := (r ∈ ·)) trivial
      (fun _ h₁ _ h₂ => ⟨h₁, h₂⟩) fun k _ => hrk k
    let a' : Fin d → complexHolomorphicSections R W :=
      fun k => complexHolomorphicRestrict (homOfLE (hWW k)) (a k)
    have ha' : ∀ k, (complexHolomorphicPresheaf R).germ W r hrW (a' k) = g k := fun k => by
      rw [complexHolomorphic_germ_restrict, ha]
    have hWV : W ≤ V := (hWW k).trans (hWk k)
    have h0 : A.presheaf.germ W r hrW (analyticSectionLinearCombination s (homOfLE hWV) e a') =
        A.presheaf.germ W r hrW 0 := by
      rw [hlc, map_zero]
      simpa only [ha'] using hg
    obtain ⟨W', hrW', iU, iV, hW'⟩ := TopCat.Presheaf.germ_eq _ r hrW hrW _ _ h0
    rw [map_zero, analyticSectionLinearCombination_restrict] at hW'
    have hz : (fun k => complexHolomorphicRestrict iU (a' k)) = fun _ => 0 := by
      refine IsAnalyticAlgebraFrame.ext s he (iU ≫ homOfLE hWV) ?_
      rw [hW']
      simp [analyticSectionLinearCombination_eq]
    rw [← ha', ← complexHolomorphic_germ_restrict iU hrW' (a' k)]
    exact (congrArg ((complexHolomorphicPresheaf R).germ W' r hrW') (congrFun hz k)).trans
      (map_zero _)
  · rintro x -
    obtain ⟨W, hWV, hrW, σ, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq _ x hr
    obtain ⟨a, rfl⟩ := (he W (homOfLE hWV)).2 σ
    rw [hlc]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- The classes of the germs of a frame of an analytic algebra form a complex basis of its
fibre. -/
theorem IsAnalyticAlgebraFrame.fibre_basis {V : Opens (complexPoints R)} {d : ℕ}
    {e : Fin d → A.presheaf.obj (op V)} (he : IsAnalyticAlgebraFrame s e) {r : complexPoints R}
    (hr : r ∈ V) :
    LinearIndependent ℂ
        (fun k => Ideal.Quotient.mk (analyticAlgebraFibreIdeal s r) (A.presheaf.germ V r hr (e k))) ∧
      ⊤ ≤ Submodule.span ℂ (Set.range fun k =>
        Ideal.Quotient.mk (analyticAlgebraFibreIdeal s r) (A.presheaf.germ V r hr (e k))) :=
  fibre_basis_of_basis (analyticAlgebraStalkScalar s r).hom
    (complexHolomorphicStalkEvaluate r).hom (complexHolomorphicStalkConstants r) _
    (complexHolomorphicStalkEvaluate_constants r) (he.stalk_basis s hr)

theorem analyticAlgebraFibre_mk_germ_scalar {V : Opens (complexPoints R)} {r : complexPoints R}
    (hr : r ∈ V) (f : complexHolomorphicSections R V) :
    Ideal.Quotient.mk (analyticAlgebraFibreIdeal s r) (A.presheaf.germ V r hr (analyticScalar s V f)) =
      algebraMap ℂ (analyticAlgebraFibre s r) (f.1 ⟨r, hr⟩) := by
  rw [analyticScalar_apply, ← analyticAlgebraStalkScalar_germ s hr f]
  change _ = Ideal.Quotient.mk _
    (analyticAlgebraStalkScalar s r (complexHolomorphicStalkConstants r (f.1 ⟨r, hr⟩)))
  rw [Ideal.Quotient.eq, ← map_sub]
  refine Ideal.mem_map_of_mem _ ?_
  rw [RingHom.mem_ker, map_sub, complexHolomorphicStalkEvaluate_constants,
    complexHolomorphicStalkEvaluate_germ, sub_self]

end AnalyticFrame

/-- Rescaling a basis by a nonzero scalar gives a basis. -/
theorem linearIndependent_span_smul {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ι : Type*} (v : ι → V) {u : K} (hu : u ≠ 0)
    (h : LinearIndependent K v ∧ ⊤ ≤ Submodule.span K (Set.range v)) :
    LinearIndependent K (fun k => u • v k) ∧
      ⊤ ≤ Submodule.span K (Set.range fun k => u • v k) := by
  refine ⟨?_, h.2.trans (Submodule.span_le.mpr ?_)⟩
  · convert h.1.units_smul (fun _ => Units.mk0 u hu) using 1
    funext k
    simp [Units.smul_def]
  · rintro _ ⟨k, rfl⟩
    have : v k = u⁻¹ • u • v k := by rw [smul_smul, inv_mul_cancel₀ hu, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))

/-- A regular function does not vanish at the complex points of its basic open. -/
theorem complexLocalValue_ne_zero_of_mem_basicOpen {R : Over (Spec (.of ℂ))} {T : R.left.Opens}
    (f : Γ(R.left, T)) {r : complexPoints R}
    (hr : r ∈ complexZariskiOpen R (R.left.basicOpen f)) :
    complexLocalValue R T f r ≠ 0 := by
  have hu : IsUnit (R.left.presheaf.map (homOfLE (R.left.basicOpen_le f)).op f) :=
    RingedSpace.isUnit_res_basicOpen _ f
  obtain ⟨v, hv⟩ := hu.map (complexAnalytification R (R.left.basicOpen f))
  have h1 := congrArg (fun a : complexHolomorphicSections R _ => a.1 ⟨r, hr⟩) v.mul_inv
  change (v : complexHolomorphicSections R _).1 ⟨r, hr⟩ *
    (↑v⁻¹ : complexHolomorphicSections R _).1 ⟨r, hr⟩ = 1 at h1
  rw [hv, complexAnalytification_apply, complexLocalValue_res _ _ hr] at h1
  exact left_ne_zero_of_mul_eq_one h1

/-! ### Fibres of the algebraic sections -/

namespace AlgebraicAlgebraAtlas

variable {R : Over (Spec (.of ℂ))} {A : (complexPoints R).Sheaf CommRingCat}
variable {s : complexHolomorphicSheaf R ⟶ A}
variable (G : AlgebraicAlgebraAtlas s) [Smooth R.hom] [IsProper R.hom]

set_option backward.isDefEq.respectTransparency false in
/-- On sections over an affine open, the structure map of the algebraization is the scalar map
of the algebraic sections. -/
theorem algebraizationHom_app_sectionsIso_hom (U : R.left.AffineZariskiSite) :
    G.algebraizationHom.app U.toOpens ≫ (G.sectionsIso U).hom = G.affineScalar.app (op U) := by
  rw [sectionsIso_hom, ← Category.assoc, ← Scheme.Hom.comp_appLE,
    appLE_congr_hom (G.ι_algebraizationHom U), Scheme.Hom.comp_appLE,
    IsAffineOpen.fromSpec_app_self, Category.assoc, Category.assoc, Scheme.Hom.map_appLE_assoc]
  have : ∀ e, (Spec.map (G.affineScalar.app (op U))).appLE ⊤ ⊤ e =
      (Spec.map (G.affineScalar.app (op U))).appTop := fun _ => Scheme.Hom.appLE_eq_app _
  rw [this, Scheme.ΓSpecIso_naturality]
  exact Iso.inv_hom_id_assoc (Scheme.ΓSpecIso _) _

/-- Over an affine open containing a complex point, there are algebraic sections whose classes
form a basis of the fibre and which generate all algebraic sections after multiplication by a
power of a regular function not vanishing at the point. -/
theorem exists_fibre_frame {W : R.left.Opens} (hW : IsAffineOpen W) {r : complexPoints R}
    (hr : r ∈ complexZariskiOpen R W) :
    ∃ (d : ℕ) (g : Γ(R.left, W)) (e : Fin d → A.presheaf.obj (op (complexZariskiOpen R W))),
      complexLocalValue R W g r ≠ 0 ∧ (∀ k, G.IsAlgebraicSection W (e k)) ∧
      (LinearIndependent ℂ (fun k => Ideal.Quotient.mk (analyticAlgebraFibreIdeal s r)
          (A.presheaf.germ _ r hr (e k))) ∧
        ⊤ ≤ Submodule.span ℂ (Set.range fun k => Ideal.Quotient.mk (analyticAlgebraFibreIdeal s r)
          (A.presheaf.germ _ r hr (e k)))) ∧
      ∀ σ, G.IsAlgebraicSection W σ → ∃ (M : ℕ) (h : Fin d → Γ(R.left, W)),
        analyticScalar s _ (complexAnalytification R W g) ^ M * σ =
          ∑ k, analyticScalar s _ (complexAnalytification R W (h k)) * e k := by
  classical
  have hx : complexPointToScheme R r ∈ W := hr
  obtain ⟨a, ha⟩ : ∃ a, complexPointToScheme R r ∈ G.opens a := by
    have : complexPointToScheme R r ∈ ⨆ a, G.opens a := by rw [G.iSup_opens]; trivial
    simpa [Opens.mem_iSup] using this
  obtain ⟨g, hDa, hxD⟩ := hW.exists_basicOpen_le ⟨_, ha⟩ hx
  have hDW : R.left.basicOpen g ≤ W := R.left.basicOpen_le g
  have hrD : r ∈ complexZariskiOpen R (R.left.basicOpen g) := hxD
  have hra : r ∈ complexZariskiOpen R (G.opens a) := ha
  let σ : Fin (G.rank a) → A.presheaf.obj (op (complexZariskiOpen R (R.left.basicOpen g))) :=
    fun k => A.presheaf.map (homOfLE (complexZariskiOpen_mono R hDa)).op (G.frame a k)
  have hσ : ∀ k, G.IsAlgebraicSection (R.left.basicOpen g) (σ k) := fun k => by
    have := G.isAlgebraicSection_combination a hDa (Pi.single k 1)
    have e1 : (fun l => complexAnalytification R (R.left.basicOpen g)
        ((Pi.single k 1 : Fin (G.rank a) → Γ(R.left, R.left.basicOpen g)) l)) =
          Pi.single k 1 := by
      funext l
      by_cases hl : l = k
      · subst hl; simp
      · simp [Pi.single_eq_of_ne hl]
    rwa [e1, analyticSectionLinearCombination_single] at this
  choose N τ hτ hστ using fun k => G.exists_pow_mul_eq_restrict hW g (hσ k)
  let Nm := Finset.univ.sup N
  have hN : ∀ k, N k ≤ Nm := fun k => Finset.le_sup (Finset.mem_univ k)
  let gs := analyticScalar s _ (complexAnalytification R W g)
  let gD := analyticScalar s _ (complexAnalytification R (R.left.basicOpen g)
    (R.left.presheaf.map (homOfLE hDW).op g))
  have hgres : A.presheaf.map (homOfLE (complexZariskiOpen_mono R hDW)).op gs = gD := by
    simp only [gs, gD]
    rw [analyticScalar_restrict, complexAnalytification_restrict_of_le R hDW]
  let e : Fin (G.rank a) → A.presheaf.obj (op (complexZariskiOpen R W)) :=
    fun k => gs ^ (Nm - N k) * τ k
  have he_res : ∀ k, A.presheaf.map (homOfLE (complexZariskiOpen_mono R hDW)).op (e k) =
      σ k * gD ^ Nm := by
    intro k
    simp only [e, map_mul, map_pow, hgres]
    rw [← hστ k, mul_left_comm, ← pow_add, Nat.sub_add_cancel (hN k)]
  have he_alg : ∀ k, G.IsAlgebraicSection W (e k) := fun k =>
    (G.algebraicSections W).mul_mem (pow_mem (G.isAlgebraicSection_scalar W g) _) (hτ k)
  have hval : complexLocalValue R W g r ≠ 0 := complexLocalValue_ne_zero_of_mem_basicOpen g hrD
  refine ⟨G.rank a, g, e, hval, he_alg, ?_, ?_⟩
  · have hmk : ∀ k, Ideal.Quotient.mk (analyticAlgebraFibreIdeal s r)
        (A.presheaf.germ _ r hr (e k)) = (complexLocalValue R W g r ^ Nm) •
          Ideal.Quotient.mk (analyticAlgebraFibreIdeal s r)
            (A.presheaf.germ _ r hra (G.frame a k)) := by
      intro k
      rw [← TopCat.Presheaf.germ_res_apply A.presheaf (homOfLE (complexZariskiOpen_mono R hDW))
        r hrD, he_res, map_mul, map_pow, map_mul, map_pow, analyticAlgebraFibre_mk_germ_scalar,
        TopCat.Presheaf.germ_res_apply, Algebra.smul_def, map_pow, mul_comm,
        complexAnalytification_apply, complexLocalValue_res hDW g hrD]
    simp only [hmk]
    exact linearIndependent_span_smul _ (pow_ne_zero _ hval) ((G.isFrame a).fibre_basis s hra)
  · intro σ' hσ'
    obtain ⟨w, hw⟩ := hσ' a
    have hDWa : R.left.basicOpen g ≤ W ⊓ G.opens a := le_inf hDW hDa
    let z : Fin (G.rank a) → Γ(R.left, R.left.basicOpen g) :=
      fun k => R.left.presheaf.map (homOfLE hDWa).op (w k)
    obtain ⟨n, hn⟩ := exists_numerators hW g z
    obtain ⟨hh, hhh⟩ := hn n le_rfl
    have hσ'D : A.presheaf.map (homOfLE (complexZariskiOpen_mono R hDW)).op σ' =
        ∑ k, analyticScalar s _ (complexAnalytification R _ (z k)) * σ k := by
      rw [show (homOfLE (complexZariskiOpen_mono R hDW)).op =
          (homOfLE (complexZariskiOpen_mono R (inf_le_left : W ⊓ G.opens a ≤ W))).op ≫
            (homOfLE (complexZariskiOpen_mono R hDWa)).op from rfl,
        A.presheaf.map_comp, ConcreteCategory.comp_apply, hw,
        G.combination_restrict a inf_le_right hDWa w, analyticSectionLinearCombination_eq]
    have hhD : ∀ k, A.presheaf.map (homOfLE (complexZariskiOpen_mono R hDW)).op
        (analyticScalar s _ (complexAnalytification R W (hh k))) =
          analyticScalar s _ (complexAnalytification R _ (z k)) * gD ^ n := by
      intro k
      rw [analyticScalar_restrict, complexAnalytification_restrict_of_le R hDW, ← hhh k, map_mul,
        map_mul, map_pow, map_pow]
    let δ := gs ^ (n + Nm) * σ' -
      ∑ k, analyticScalar s _ (complexAnalytification R W (hh k)) * e k
    have hδ : G.IsAlgebraicSection W δ :=
      (G.algebraicSections W).sub_mem ((G.algebraicSections W).mul_mem
        (pow_mem (G.isAlgebraicSection_scalar W g) _) hσ')
        ((G.algebraicSections W).sum_mem fun k _ => (G.algebraicSections W).mul_mem
          (G.isAlgebraicSection_scalar W (hh k)) (he_alg k))
    have hδ0 : A.presheaf.map (homOfLE (complexZariskiOpen_mono R hDW)).op δ = 0 := by
      simp only [δ]
      rw [map_sub, map_mul, map_pow, hgres, hσ'D, map_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [map_mul, hhD, he_res]
      ring
    obtain ⟨L, hL⟩ := G.exists_pow_scalar_mul_eq_zero hW g hδ hδ0
    refine ⟨L + (n + Nm), fun k => g ^ L * hh k, ?_⟩
    simp only [δ, mul_sub, sub_eq_zero] at hL
    rw [pow_add, mul_assoc, hL, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul, map_pow, mul_assoc]

/-! ### The fibre comparison over an open subscheme -/

section Square

variable {X Y : Over (Spec (.of ℂ))} {j : X ⟶ R} [IsOpenImmersion j.left] {q : Y ⟶ X}
  {i : Y.left ⟶ G.algebraization}

theorem appIso_hom_comp_app_eq (h : IsPullback q.left i j.left G.algebraizationHom)
    (U : X.left.Opens) :
    (j.left.appIso U).hom ≫ q.left.app U = G.algebraizationHom.app (j.left ''ᵁ U) ≫
      i.appLE (G.algebraizationHom ⁻¹ᵁ (j.left ''ᵁ U)) (q.left ⁻¹ᵁ U)
        (preimage_preimage_image_of_isPullback h U).ge := by
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.app_eq_appLE q.left, Scheme.Hom.appLE_comp_appLE,
    appLE_congr_hom h.w, Scheme.Hom.comp_appLE]

theorem appLE_comp_squareSectionMap (h : IsPullback q.left i j.left G.algebraizationHom)
    (U : X.left.Opens) :
    i.appLE (G.algebraizationHom ⁻¹ᵁ (j.left ''ᵁ U)) (q.left ⁻¹ᵁ U)
        (preimage_preimage_image_of_isPullback h U).ge ≫ G.squareSectionMap h U =
      G.sectionMapApp (j.left ''ᵁ U) := by
  have := isIso_appLE_of_isPullback h U
  simp only [squareSectionMap, IsIso.hom_inv_id_assoc]

/-- Over an affine open, the sections of the pullback are the algebraic sections over the image
of the open. -/
def squareSectionsIso (h : IsPullback q.left i j.left G.algebraizationHom) {U : X.left.Opens}
    (hU : IsAffineOpen U) :
    Γ(Y.left, q.left ⁻¹ᵁ U) ≅
      G.affineSections.obj (op ⟨j.left ''ᵁ U, hU.image_of_isOpenImmersion j.left⟩) :=
  haveI := isIso_appLE_of_isPullback h U
  (asIso (i.appLE (G.algebraizationHom ⁻¹ᵁ (j.left ''ᵁ U)) (q.left ⁻¹ᵁ U)
    (preimage_preimage_image_of_isPullback h U).ge)).symm ≪≫
    G.sectionsIso ⟨j.left ''ᵁ U, hU.image_of_isOpenImmersion j.left⟩

theorem squareSectionMap_eq (h : IsPullback q.left i j.left G.algebraizationHom)
    {U : X.left.Opens} (hU : IsAffineOpen U) (b : Γ(Y.left, q.left ⁻¹ᵁ U)) :
    G.squareSectionMap h U b = ((G.squareSectionsIso h hU).hom b).1 := by
  have key : G.squareSectionMap h U = (G.squareSectionsIso h hU).hom ≫
      CommRingCat.ofHom (G.algebraicSections (j.left ''ᵁ U)).subtype := by
    simp only [squareSectionMap, squareSectionsIso, Iso.trans_hom, Iso.symm_hom, asIso_inv]
    rw [show G.sectionMapApp (j.left ''ᵁ U) = _ from
      G.sectionMapApp_affine ⟨j.left ''ᵁ U, hU.image_of_isOpenImmersion j.left⟩]
    exact (Category.assoc _ _ _).symm
  exact ConcreteCategory.congr_hom key b

theorem isAlgebraicSection_squareSectionMap (h : IsPullback q.left i j.left G.algebraizationHom)
    {U : X.left.Opens} (hU : IsAffineOpen U) (b : Γ(Y.left, q.left ⁻¹ᵁ U)) :
    G.IsAlgebraicSection (j.left ''ᵁ U) (G.squareSectionMap h U b) := by
  rw [G.squareSectionMap_eq h hU]
  exact ((G.squareSectionsIso h hU).hom b).2

theorem squareSectionMap_injective (h : IsPullback q.left i j.left G.algebraizationHom)
    {U : X.left.Opens} (hU : IsAffineOpen U) : Function.Injective (G.squareSectionMap h U) := by
  intro b b' e
  rw [G.squareSectionMap_eq h hU, G.squareSectionMap_eq h hU] at e
  exact (G.squareSectionsIso h hU).commRingCatIsoToRingEquiv.injective (Subtype.ext e)

theorem exists_squareSectionMap_eq (h : IsPullback q.left i j.left G.algebraizationHom)
    {U : X.left.Opens} (hU : IsAffineOpen U) (σ : A.presheaf.obj (op (complexZariskiOpen R
      (j.left ''ᵁ U)))) (hσ : G.IsAlgebraicSection (j.left ''ᵁ U) σ) :
    ∃ b, G.squareSectionMap h U b = σ := by
  obtain ⟨b, hb⟩ := (G.squareSectionsIso h hU).commRingCatIsoToRingEquiv.surjective ⟨σ, hσ⟩
  exact ⟨b, (G.squareSectionMap_eq h hU b).trans (congrArg Subtype.val hb)⟩

/-- Regular functions on the image of an affine open act on the sections of the pullback as
their analytifications. -/
theorem squareSectionMap_scalar (h : IsPullback q.left i j.left G.algebraizationHom)
    {U : X.left.Opens} (hU : IsAffineOpen U) (z : Γ(R.left, j.left ''ᵁ U)) :
    G.squareSectionMap h U (q.left.app U ((j.left.appIso U).hom z)) =
      analyticScalar s _ (complexAnalytification R _ z) := by
  let W : R.left.AffineZariskiSite := ⟨j.left ''ᵁ U, hU.image_of_isOpenImmersion j.left⟩
  have key : (j.left.appIso U).hom ≫ q.left.app U ≫ G.squareSectionMap h U =
      G.affineScalar.app (op W) ≫ CommRingCat.ofHom (G.algebraicSections W.toOpens).subtype := by
    rw [← Category.assoc, G.appIso_hom_comp_app_eq h U, Category.assoc,
      G.appLE_comp_squareSectionMap h U,
      show G.sectionMapApp (j.left ''ᵁ U) = _ from G.sectionMapApp_affine W]
    calc _ = (G.algebraizationHom.app W.toOpens ≫ (G.sectionsIso W).hom) ≫
          CommRingCat.ofHom (G.algebraicSections W.toOpens).subtype := (Category.assoc _ _ _).symm
      _ = _ := by rw [G.algebraizationHom_app_sectionsIso_hom W]; rfl
  exact ConcreteCategory.congr_hom key z

end Square

end AlgebraicAlgebraAtlas

local notation "complexMap" => CategoryTheory.Functor.map (schemePointTopCatFunctor ℂ ℂ)

/-- Evaluation at a complex point of an open subscheme of a regular function on the image. -/
theorem complexSectionEvaluate_appIso {X R : Over (Spec (.of ℂ))} (j : X ⟶ R)
    [IsOpenImmersion j.left] {U : X.left.Opens} (x : complexZariskiOpen X U)
    (z : Γ(R.left, j.left ''ᵁ U)) :
    complexSectionEvaluate x ((j.left.appIso U).hom z) =
      complexLocalValue R (j.left ''ᵁ U) z (complexMap j x.1) := by
  rw [complexSectionEvaluate_apply, complexLocalValue_map, Scheme.Hom.appIso_hom,
    ConcreteCategory.comp_apply]
  exact complexLocalValue_res (j.left.preimage_image_eq U).ge _ x.2

/-- Scalar multiplication through the base in a fibre tensor product. -/
theorem tmul_algebraMap_mul {S T : Type*} [CommRing S] [CommRing T] [Algebra S T]
    (ev : S →+* ℂ) (c : S) (y : T) :
    letI := ev.toAlgebra
    (1 : ℂ) ⊗ₜ[S] (algebraMap S T c * y) = ev c • ((1 : ℂ) ⊗ₜ[S] y) := by
  let := ev.toAlgebra
  rw [← Algebra.smul_def, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def,
    mul_one, smul_eq_mul, mul_one]
  rfl

namespace AlgebraicAlgebraAtlas

variable {R : Over (Spec (.of ℂ))} {A : (complexPoints R).Sheaf CommRingCat}
variable {s : complexHolomorphicSheaf R ⟶ A}
variable (G : AlgebraicAlgebraAtlas s) [Smooth R.hom] [IsProper R.hom]
variable {X Y : Over (Spec (.of ℂ))} {j : X ⟶ R} [IsOpenImmersion j.left] {q : Y ⟶ X}
  {i : Y.left ⟶ G.algebraization}

theorem squareFibre_commutes (h : IsPullback q.left i j.left G.algebraizationHom)
    {U : X.left.Opens} (hU : IsAffineOpen U) (x : complexZariskiOpen X U) (z : Γ(X.left, U)) :
    Ideal.Quotient.mk (analyticAlgebraFibreIdeal s (complexMap j x.1))
      (A.presheaf.germ _ (complexMap j x.1) (complexZariskiOpen_map_mem_image j x)
        (G.squareSectionMap h U (q.left.app U z))) =
      algebraMap ℂ (analyticAlgebraFibre s (complexMap j x.1)) (complexSectionEvaluate x z) := by
  obtain ⟨z, rfl⟩ : ∃ z', (j.left.appIso U).hom z' = z :=
    ⟨(j.left.appIso U).inv z, Iso.inv_hom_id_apply _ _⟩
  rw [G.squareSectionMap_scalar h hU, analyticAlgebraFibre_mk_germ_scalar,
    complexAnalytification_apply, complexSectionEvaluate_appIso]

/-- A complex linear map from the algebraic fibre to the analytic fibre which sends `1 ⊗ b` to the
class of the germ of the section corresponding to `b` is bijective. -/
theorem squareFibre_bijective (h : IsPullback q.left i j.left G.algebraizationHom)
    {U : X.left.Opens} (hU : IsAffineOpen U) (x : complexZariskiOpen X U) :
    letI := complexSectionAlgebra X U
    letI := (q.left.app U).hom.toAlgebra
    letI := (complexSectionEvaluate x).toRingHom.toAlgebra
    ∀ f : (ℂ ⊗[Γ(X.left, U)] Γ(Y.left, q.left ⁻¹ᵁ U)) →ₗ[ℂ]
        analyticAlgebraFibre s (complexMap j x.1),
      (∀ b, f (1 ⊗ₜ b) = Ideal.Quotient.mk _ (A.presheaf.germ _ (complexMap j x.1)
        (complexZariskiOpen_map_mem_image j x) (G.squareSectionMap h U b))) →
      Function.Bijective f := by
  let := complexSectionAlgebra X U
  let := (q.left.app U).hom.toAlgebra
  let := (complexSectionEvaluate x).toRingHom.toAlgebra
  intro f hf
  obtain ⟨d, g, e, hval, he_alg, hbasis, hspan⟩ :=
    G.exists_fibre_frame (hU.image_of_isOpenImmersion j.left) (complexZariskiOpen_map_mem_image j x)
  choose b hb using fun k => G.exists_squareSectionMap_eq h hU (e k) (he_alg k)
  have hfv : (f ∘ fun k => (1 : ℂ) ⊗ₜ[Γ(X.left, U)] b k) = fun k =>
      Ideal.Quotient.mk (analyticAlgebraFibreIdeal s (complexMap j x.1))
        (A.presheaf.germ _ (complexMap j x.1) (complexZariskiOpen_map_mem_image j x) (e k)) := by
    funext k
    simp only [Function.comp_apply, hf, hb]
  refine bijective_of_span_of_basis f (fun k => (1 : ℂ) ⊗ₜ[Γ(X.left, U)] b k) ?_
    (hfv ▸ hbasis.1) (hfv ▸ hbasis.2)
  have hone : ∀ y : Γ(Y.left, q.left ⁻¹ᵁ U), (1 : ℂ) ⊗ₜ[Γ(X.left, U)] y ∈
      Submodule.span ℂ (Set.range fun k => (1 : ℂ) ⊗ₜ[Γ(X.left, U)] b k) := by
    intro y
    obtain ⟨M, hh, hM⟩ := hspan _ (G.isAlgebraicSection_squareSectionMap h hU y)
    have hy : q.left.app U ((j.left.appIso U).hom (g ^ M)) * y =
        ∑ k, q.left.app U ((j.left.appIso U).hom (hh k)) * b k := by
      apply G.squareSectionMap_injective h hU
      simp only [map_mul, map_sum, map_pow, G.squareSectionMap_scalar h hU, hb] at hM ⊢
      exact hM
    have h1 := congrArg (fun t => (1 : ℂ) ⊗ₜ[Γ(X.left, U)] t) hy
    simp only [TensorProduct.tmul_sum] at h1
    change (1 : ℂ) ⊗ₜ[Γ(X.left, U)] (algebraMap _ _ ((j.left.appIso U).hom (g ^ M)) * y) =
      ∑ k, (1 : ℂ) ⊗ₜ[Γ(X.left, U)] (algebraMap _ _ ((j.left.appIso U).hom (hh k)) * b k) at h1
    simp only [tmul_algebraMap_mul] at h1
    have hne : (complexSectionEvaluate x).toRingHom ((j.left.appIso U).hom (g ^ M)) ≠ 0 := by
      change complexSectionEvaluate x _ ≠ 0
      rw [map_pow, map_pow, complexSectionEvaluate_appIso]
      exact pow_ne_zero _ hval
    have h2 : (1 : ℂ) ⊗ₜ[Γ(X.left, U)] y =
        ((complexSectionEvaluate x).toRingHom ((j.left.appIso U).hom (g ^ M)))⁻¹ •
          ∑ k, (complexSectionEvaluate x).toRingHom ((j.left.appIso U).hom (hh k)) •
            ((1 : ℂ) ⊗ₜ[Γ(X.left, U)] b k) := by
      rw [← h1, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k)))
  rintro t -
  induction t using TensorProduct.inductionOn with
  | tmul c y =>
    rw [show c ⊗ₜ[Γ(X.left, U)] y = c • ((1 : ℂ) ⊗ₜ[Γ(X.left, U)] y) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ _ (hone y)
  | add t t' ht ht' => exact add_mem ht ht'

/-- The comparison of the algebraic and analytic fibres at a complex point of an affine open of
the open subscheme. -/
def squareFibreEquiv (h : IsPullback q.left i j.left G.algebraizationHom) (U : X.left.Opens)
    (hU : IsAffineOpen U) (x : complexZariskiOpen X U) :
    letI := complexSectionAlgebra X U
    letI := (q.left.app U).hom.toAlgebra
    letI := (complexSectionEvaluate x).toRingHom.toAlgebra
    (ℂ ⊗[Γ(X.left, U)] Γ(Y.left, q.left ⁻¹ᵁ U)) ≃ₐ[ℂ]
      analyticAlgebraFibre s (complexMap j x.1) :=
  letI := complexSectionAlgebra X U
  letI := (q.left.app U).hom.toAlgebra
  letI := (complexSectionEvaluate x).toRingHom.toAlgebra
  letI : Algebra Γ(X.left, U) (analyticAlgebraFibre s (complexMap j x.1)) :=
    ((algebraMap ℂ _).comp (complexSectionEvaluate x).toRingHom).toAlgebra
  haveI : IsScalarTower Γ(X.left, U) ℂ (analyticAlgebraFibre s (complexMap j x.1)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ρ : Γ(Y.left, q.left ⁻¹ᵁ U) →ₐ[Γ(X.left, U)] analyticAlgebraFibre s (complexMap j x.1) :=
    { toRingHom := (Ideal.Quotient.mk _).comp ((A.presheaf.germ _ (complexMap j x.1)
          (complexZariskiOpen_map_mem_image j x)).hom.comp (G.squareSectionMap h U).hom)
      commutes' := fun z => G.squareFibre_commutes h hU x z }
  AlgEquiv.ofBijective (AlgHom.liftEquiv _ _ _ _ ρ)
    (G.squareFibre_bijective h hU x (AlgHom.liftEquiv _ _ _ _ ρ).toLinearMap fun b => by
      rw [AlgHom.toLinearMap_apply, AlgHom.liftEquiv_tmul, one_smul]
      rfl)

theorem squareFibreEquiv_tmul (h : IsPullback q.left i j.left G.algebraizationHom)
    (U : X.left.Opens) (hU : IsAffineOpen U) (x : complexZariskiOpen X U)
    (b : Γ(Y.left, q.left ⁻¹ᵁ U)) :
    letI := complexSectionAlgebra X U
    letI := (q.left.app U).hom.toAlgebra
    letI := (complexSectionEvaluate x).toRingHom.toAlgebra
    G.squareFibreEquiv h U hU x (1 ⊗ₜ[Γ(X.left, U)] b) =
      Ideal.Quotient.mk _ (A.presheaf.germ (complexZariskiOpen R (j.left ''ᵁ U))
        (complexMap j x.1) (complexZariskiOpen_map_mem_image j x) (G.squareSectionMap h U b)) := by
  let := complexSectionAlgebra X U
  let := (q.left.app U).hom.toAlgebra
  let := (complexSectionEvaluate x).toRingHom.toAlgebra
  rw [show G.squareFibreEquiv h U hU x (1 ⊗ₜ[Γ(X.left, U)] b) = (1 : ℂ) •
      Ideal.Quotient.mk _ (A.presheaf.germ (complexZariskiOpen R (j.left ''ᵁ U))
        (complexMap j x.1) (complexZariskiOpen_map_mem_image j x) (G.squareSectionMap h U b))
      from rfl, one_smul]

end AlgebraicAlgebraAtlas

end Langlands.Cohomology.ArtinComparison
