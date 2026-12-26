import Langlands.Stabilization.Local.Weighted.Expansions.CorrectionExpansion
import Langlands.Stabilization.Local.Weighted.Expansions.RootExpansionProof
import Langlands.Endoscopy.Weighted.LogGerm.LeviRecursionProof

/-! # Inverting estimates by the actual Levi correction coefficients

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.3.2(3),
printed p. 281, deduced from the row estimates of II.1.7(12), p. 203. The signed sum of
the rows cancels pointwise by the inversion formula II.3.2(4) (`inversion`), and
multiplication by a signed correction coefficient preserves equivalence, because
`rootExpansion` writes that coefficient as a constant combination of products of
logarithms, each of which costs half of the saving exponent by `logError` (II.3.1(1)). -/

noncomputable section
open Classical Langlands.GMFamily Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.Weighted.LogGerm
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v

namespace CorrectionRows

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a L K : Submodule ℝ E}

private def roots (R : Finset E) (K : Submodule ℝ E) :=
  R.filter fun β => restrictedRoot K β = 0

private lemma subsystem (hR : IsRootSet R) (ha : IsLeviSpace R a) (hK : K ∈ leviSpaces R a) :
    IsRootSet (roots R K) ∧ IsLeviSpace (roots R K) a ∧ centralSpace (roots R K) = K := by
  obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hK
  rw [roots, ← CorrectionMatrix.face_roots hR hQ]
  refine ⟨isRootSet_leviRoots hR hQ, isLeviSpace_leviRoots_of_mem_faces hR ha hQ, ?_⟩
  obtain ⟨q,hq,rfl⟩ := mem_faces_iff.mp hQ
  rw [faceSpace_posSet_eq hR ha hq]
  ext x
  rw [mem_centralSpace_iff, mem_leviSpaceOf_iff]
  simp only [mem_leviRoots_posSet hR, and_imp]

private lemma super_levi {T : Finset E} (h : T ⊆ R) (hL : IsLeviSpace T L) :
    IsLeviSpace R L := by
  obtain ⟨p,hp⟩ := exists_regular_point R L
  refine ⟨p, le_antisymm ?_ ?_⟩
  · intro y hy
    refine mem_leviSpaceOf_iff.mpr fun x hx hxp => ?_
    have hz : restrictedRoot L x = 0 := by
      by_contra hn
      exact hp.2 x hx hn hxp
    exact (restrictedRoot_eq_zero_iff_forall_inner _ _).mp hz _ hy
  · have hle : leviSpaceOf R p ≤ leviSpaceOf T p :=
      fun _ hy => mem_leviSpaceOf_iff.mpr fun x hx => mem_leviSpaceOf_iff.mp hy x (h hx)
    exact hle.trans (leviSpaceOf_le_of_mem hL hp.1)

private lemma interval (hR : IsRootSet R) (ha : IsLeviSpace R a) (hK : K ∈ leviSpaces R a) :
    leviSpaces (roots R K) a = (leviSpaces R a).filter fun L => K ≤ L := by
  obtain ⟨hr,hl,hz⟩ := subsystem hR ha hK
  ext L
  rw [mem_leviSpaces_iff hr hl, Finset.mem_filter, mem_leviSpaces_iff hR ha]
  constructor
  · rintro ⟨hle,hL⟩
    exact ⟨⟨hle,super_levi (Finset.filter_subset _ _) hL⟩,
      hz ▸ GMFamily.centralSpace_le_of_isLeviSpace hL⟩
  · rintro ⟨⟨hle,hL⟩,hKL⟩
    have hm : K ∈ leviSpaces R L := (mem_leviSpaces_iff hR hL K).mpr
      ⟨hKL, ((mem_leviSpaces_iff hR ha K).mp hK).2⟩
    exact ⟨hle,(subsystem hR hL hm).2.1⟩

omit [FiniteDimensional ℝ E] in
private lemma row (hR : IsRootSet R) (ha : IsLeviSpace R a) (hL : L ∈ leviSpaces R a) :
    leviSpaces R L = (leviSpaces R a).filter fun K => K ≤ L := by
  obtain ⟨hle,hL'⟩ := (mem_leviSpaces_iff hR ha L).mp hL
  ext K
  rw [mem_leviSpaces_iff hR hL', Finset.mem_filter, mem_leviSpaces_iff hR ha]
  exact ⟨fun h => ⟨⟨h.1.trans hle,h.2⟩,h.1⟩, fun h => ⟨h.2,h.1.2⟩⟩

private lemma interchange (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (g : Submodule ℝ E → Submodule ℝ E → ℂ) :
    (∑ L ∈ leviSpaces R a, ∑ K ∈ leviSpaces R L, g L K) =
      ∑ K ∈ leviSpaces R a, ∑ L ∈ leviSpaces (roots R K) a, g L K := by
  trans ∑ L ∈ leviSpaces R a, ∑ K ∈ leviSpaces R a, if K ≤ L then g L K else 0
  · exact Finset.sum_congr rfl fun L hL => by rw [row hR ha hL, Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun K hK => by rw [interval hR ha hK, Finset.sum_filter]

private lemma nested (h : K ≤ L) (c : Finset E → StrongDual ℝ a → ℂ) :
    leviCorrection (roots R K) a L c = leviCorrection R a L c := by
  have he : (roots R K).filter (fun β => restrictedRoot L β = 0) = roots R L := by
    ext β
    simp only [roots, Finset.mem_filter]
    exact ⟨fun hh => ⟨hh.1.1,hh.2⟩, fun hh => ⟨⟨hh.1,
      (restrictedRoot_eq_zero_iff_forall_inner _ _).mpr fun y hy =>
        (restrictedRoot_eq_zero_iff_forall_inner _ _).mp hh.2 y (h hy)⟩,hh.2⟩⟩
  rw [leviCorrection, he]
  rfl

private def signed (R : Finset E) (a L : Submodule ℝ E)
    (r : Finset E → StrongDual ℝ a → ℂ) :=
  (-1 : ℂ) ^ (Module.finrank ℝ a - Module.finrank ℝ L) * leviCorrection R a L r

private theorem cancel_rows (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (q b : a → ℝ) (f : Submodule ℝ E → ℂ) :
    let r := correctionFamily a (fun α => q α • α) b
    (∑ L ∈ leviSpaces R a, signed R a L r *
      ∑ K ∈ leviSpaces R L, familyZeroValue (roots R K) L
        (inducedFamily (roots R K) L a r) * f K) = f a := by
  intro r
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [interchange hR ha]
  trans ∑ K ∈ leviSpaces R a, if a = K then f K else 0
  · refine Finset.sum_congr rfl fun K hK => ?_
    obtain ⟨hr,hl,hz⟩ := subsystem hR ha hK
    have hi := inversion _ _ hr hl (fun α => q α • α) b (fun α _ _ => ⟨q α,rfl⟩)
    dsimp only at hi
    rw [hz] at hi
    have he : (if a = K then f K else 0) = (if a = K then 1 else 0 : ℂ) * f K := by
      split <;> simp
    rw [← Finset.sum_mul, he, ← hi]
    refine congrArg (· * f K) ?_
    refine Finset.sum_congr rfl fun L hL => ?_
    rw [interval hR ha hK] at hL
    have hKL := (Finset.mem_filter.mp hL).2
    rw [nested hKL]
    rfl
  simp [self_mem_leviSpaces hR ha]

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I : Type} [Fintype I]
  {S : Finset (I → ℤ)} {d : Torus F I → ℝ}
  {u v : Torus F I → ℂ}

private lemma sum_equiv {ι : Type*} (hd : IsRadius d) (s : Finset ι)
    (x y : ι → Torus F I → ℂ) (h : ∀ i ∈ s, Equivalent S d (x i) (y i)) :
    Equivalent S d (fun t => ∑ i ∈ s, x i t) (fun t => ∑ i ∈ s, y i t) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Equivalent.refl _ hd _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add hd
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

variable [CharZero F]

private lemma log_equiv (hd : IsRadius d) {α : I → ℤ} (hα : α ∈ S) (h : Equivalent S d u v) :
    let g : Torus F I → ℂ := monomial (fun _ : Fin 1 => α)
    Equivalent S d (g * u) (g * v) := by
  intro g
  obtain ⟨r,hr,he⟩ := h
  refine ⟨r/2, half_pos hr, ?_⟩
  rw [← mul_sub]
  exact logError F I S d hd α hα r hr _ he

omit [FiniteDimensional ℝ E] in
private lemma prod_equiv (hd : IsRadius d) (a : Submodule ℝ E)
    (q : a → ℝ) (χ : a → I → ℤ) (B : Finset a) (hχ : ∀ α ∈ B, χ α ∈ S)
    (h : Equivalent S d u v) :
    let p := fun t => ∏ α ∈ B, ((q α * Real.log (perturbationBase a F χ t α) / 2 : ℝ) : ℂ)
    Equivalent S d (fun t => p t * u t) (fun t => p t * v t) := by
  dsimp only
  induction B using Finset.induction_on with
  | empty => simpa
  | @insert α B hα ih =>
    have h' := ih (fun β hβ => hχ β (Finset.mem_insert_of_mem hβ))
    have h'' := (log_equiv hd (hχ _ (Finset.mem_insert_self _ _)) h').smul ((q α : ℂ) / 2)
    convert h'' using 1 <;> funext t <;>
      simp only [Finset.prod_insert hα, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, monomial,
        Fintype.prod_unique, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_mul,
        perturbationBase, rootBase] <;> ring

private lemma multiply (hd : IsRadius d) (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hL : L ∈ leviSpaces R a) (q : a → ℝ) (χ : a → I → ℤ)
    (hχ : ∀ α ∈ (restrictedRoots a R).erase 0, χ α ∈ S) (h : Equivalent S d u v) :
    let r := fun t => correctionFamily a (fun α => q α • α) (perturbationBase a F χ t)
    Equivalent S d (fun t => signed R a L (r t) * u t)
      (fun t => signed R a L (r t) * v t) := by
  intro r
  obtain ⟨hr,hl,hz⟩ := subsystem hR ha hL
  let T := (restrictedRoots a (roots R L)).erase 0
  let n := Module.finrank ℝ a - Module.finrank ℝ L
  let p (B : Finset a) (t : Torus F I) :=
    ∏ α ∈ B, ((q α * Real.log (perturbationBase a F χ t α) / 2 : ℝ) : ℂ)
  let C (B : Finset a) := (-1 : ℂ) ^ n * (gramVolume (fun α : B => (α : a)) : ℂ)
  have he (t : Torus F I) (z : ℂ) :
      signed R a L (r t) * z = ∑ B ∈ T.powersetCard n, C B * (p B t * z) := by
    have he' := rootExpansion _ _ hr hl q (perturbationBase a F χ t)
    dsimp only at he'
    rw [hz] at he'
    change (-1 : ℂ) ^ n * familyZeroValue (roots R L) a (r t) * z = _
    unfold r
    rw [he', Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun B _ => by dsimp only [C,p,n]; ring
  simp only [he]
  refine sum_equiv hd (T.powersetCard n) (fun B t => C B * (p B t * u t))
    (fun B t => C B * (p B t * v t)) fun B hB => ?_
  have hb (α : a) (hα : α ∈ B) : χ α ∈ S := by
    apply hχ
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hB).1 hα)
    exact Finset.mem_erase.mpr ⟨hne, Finset.image_subset_image (Finset.filter_subset _ _) hm⟩
  exact (prod_equiv hd a q χ B hb h).smul (C B)

end CorrectionRows
open CorrectionRows

/-- MW II.3.2(3), given the corrected estimates on all larger Levis. -/
theorem correctionExpansion : CorrectionExpansionStatement.{u, v} := by
  intro F _ _ _ _ _ I _ S d hd E _ _ _ R a hR ha q χ hχ c f r T h
  let g (L : Submodule ℝ E) (t : Torus F I) :=
    ∑ K ∈ leviSpaces R L,
      familyZeroValue (T K) L (inducedFamily (T K) L a (r t)) * f K t
  have he : (fun t => ∑ L ∈ leviSpaces R a, signed R a L (r t) * g L t) = f a := by
    funext t
    exact cancel_rows hR ha q (perturbationBase a F χ t) (fun K => f K t)
  rw [← he]
  refine sum_equiv hd (leviSpaces R a) (fun L t => signed R a L (r t) * g L t)
    (fun L t => signed R a L (r t) * c L) fun L hL => ?_
  exact multiply hd hR ha hL q χ hχ (h L hL).symm

end Langlands.Stabilization.Local.Weighted.Expansions
