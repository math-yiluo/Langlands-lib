import Langlands.Topology.SemialgebraicTriangulation.Reduction
import Langlands.Topology.SemialgebraicTriangulation.CylindricalAdjacencyProof
import Langlands.Topology.SemialgebraicTriangulation.QuasiMonicShearProof

/-! # Finite preconnected covers for real algebraic incidence sets -/

noncomputable section
open Set MvPolynomial Langlands.Topology.SemialgebraicTriangulation
open scoped Topology
set_option autoImplicit false

namespace Langlands.Endoscopy.GeometricTransfer

/-- A finite cover by preconnected subsets, for passing from local constancy
on a space of conjugating matrices to a finite list of orbits. -/
structure PreconnectedCover {X : Type*} [TopologicalSpace X] (s : Set X) where
  sets : Set (Set X)
  finite : sets.Finite
  inside : ∀ Z ∈ sets, Z ⊆ s
  connected : ∀ Z ∈ sets, IsPreconnected Z
  covers : ∀ x ∈ s, ∃ Z ∈ sets, x ∈ Z

namespace PreconnectedCover

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {s : Set X} {t : Set Y}

/-- Push a cover along a continuous surjection of the given sets. -/
def map (A : PreconnectedCover s) (f : X → Y) (hf : ContinuousOn f s) (he : f '' s = t) :
    PreconnectedCover t where
  sets := (fun Z => f '' Z) '' A.sets
  finite := A.finite.image _
  inside := by
    rintro _ ⟨Z, hz, rfl⟩
    exact he ▸ image_mono (A.inside Z hz)
  connected := by
    rintro _ ⟨Z, hz, rfl⟩
    exact (A.connected Z hz).image f (hf.mono (A.inside Z hz))
  covers := by
    rw [← he]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Z, hz, hxz⟩ := A.covers x hx
    exact ⟨_, ⟨Z, hz, rfl⟩, x, hxz, rfl⟩

/-- A relation that identifies all sufficiently close points in the set
has a finite family of representatives if it is symmetric and transitive. -/
theorem representatives (A : PreconnectedCover s) (R : X → X → Prop)
    (h : ∀ x ∈ s, ∀ᶠ y in 𝓝[s] x, R x y)
    (ht : ∀ x y z, x ∈ s → y ∈ s → z ∈ s → R x y → R y z → R x z)
    (hs : ∀ x y, x ∈ s → y ∈ s → R x y → R y x) :
    ∃ F ⊆ s, F.Finite ∧ ∀ x ∈ s, ∃ y ∈ F, R y x := by
  classical
  let B := {Z ∈ A.sets | Z.Nonempty}
  let rep (Z : B) := Z.property.2.choose
  have mem (Z : B) : rep Z ∈ Z.val := Z.property.2.choose_spec
  let := (A.finite.subset (show B ⊆ A.sets from fun _ hz => hz.1)).to_subtype
  refine ⟨range rep, ?_, finite_range _, ?_⟩
  · rintro _ ⟨Z, rfl⟩
    exact A.inside _ Z.property.1 (mem Z)
  · intro x hx
    obtain ⟨Z, hz, hxz⟩ := A.covers x hx
    let W : B := ⟨Z, hz, x, hxz⟩
    have sub := A.inside Z hz
    exact ⟨rep W, mem_range_self _, (A.connected Z hz).induction₂ R
      (fun y hy => (h y (sub hy)).filter_mono (nhdsWithin_mono _ sub))
      (fun a b c ha hb hc => ht a b c (sub ha) (sub hb) (sub hc))
      (fun a b ha hb => hs a b (sub ha) (sub hb)) (mem W) hxz⟩

private theorem lift_cells {n : ℕ} (P : Finset (MvPolynomial (Fin (n + 1)) ℝ))
    (hP : ∀ p ∈ P, IsQuasiMonic p)
    (ih : ∀ Q : Finset (MvPolynomial (Fin n) ℝ),
      ∃ A : PreconnectedCover (univ : Set (Fin n → ℝ)),
        ∀ Z ∈ A.sets, ∀ q ∈ Q, ∀ x ∈ Z, ∀ y ∈ Z,
          SignType.sign (eval x q) = SignType.sign (eval y q)) :
    ∃ A : PreconnectedCover (univ : Set (Fin (n + 1) → ℝ)),
      ∀ Z ∈ A.sets, ∀ p ∈ P, ∀ x ∈ Z, ∀ y ∈ Z,
        SignType.sign (eval x p) = SignType.sign (eval y p) := by
  classical
  obtain ⟨Q, hQ, hd, hpq⟩ := exists_pderiv_closed P hP
  obtain ⟨B, hb⟩ := cylindricalAdjacency n Q hQ hd
  obtain ⟨A, ha⟩ := ih B
  have lift (Z : A.sets) :
      ∃ C : PreconnectedCover (Fin.tail ⁻¹' Z.val : Set (Fin (n + 1) → ℝ)),
        ∀ W ∈ C.sets, ∀ p ∈ P, ∀ x ∈ W, ∀ y ∈ W,
          SignType.sign (eval x p) = SignType.sign (eval y p) := by
    have hZ := A.connected _ Z.property
    obtain ⟨l, ξ, hc, hm, -, hi⟩ := hb _ hZ (ha _ Z.property)
    let cell (v : Fin l → SignType) : Set (Fin (n + 1) → ℝ) :=
      {w | Fin.tail w ∈ Z.val ∧ ∀ j, SignType.sign (w 0 - ξ j (Fin.tail w)) = v j}
    let D := {v | (cell v).Nonempty}
    refine ⟨⟨cell '' D, (toFinite D).image _, ?_, ?_, ?_⟩, ?_⟩
    · rintro _ ⟨v, _, rfl⟩ x hx
      exact hx.1
    · rintro _ ⟨v, ⟨w, hw⟩, rfl⟩
      have hv : v = fun j => SignType.sign (w 0 - ξ j (Fin.tail w)) :=
        funext fun j => (hw.2 j).symm
      rw [hv]
      exact isPreconnected_cellOver hZ (fun j => (hc j).mono subset_closure) hm hw.1 (w 0)
    · intro x hx
      let v := fun j => SignType.sign (x 0 - ξ j (Fin.tail x))
      have h : x ∈ cell v := ⟨hx, fun _ => rfl⟩
      exact ⟨_, ⟨v, ⟨x, h⟩, rfl⟩, h⟩
    · rintro _ ⟨v, _, rfl⟩ p hp x hx y hy
      have h := hi p (hpq hp) (Fin.tail x) hx.1 (Fin.tail y) hy.1 (x 0) (y 0)
        (fun j => (hx.2 j).trans (hy.2 j).symm)
      simpa only [Fin.cons_self_tail] using h
  choose C hC using lift
  let := A.finite.to_subtype
  refine ⟨⟨⋃ Z, (C Z).sets, finite_iUnion fun Z => (C Z).finite,
    fun _ _ => subset_univ _, ?_, ?_⟩, ?_⟩
  · intro W hw
    obtain ⟨Z, hz⟩ := mem_iUnion.mp hw
    exact (C Z).connected W hz
  · intro x _
    obtain ⟨Z, hz, hx⟩ := A.covers (Fin.tail x) (mem_univ _)
    obtain ⟨W, hw, hwx⟩ := (C ⟨Z, hz⟩).covers x hx
    exact ⟨W, mem_iUnion.mpr ⟨⟨Z, hz⟩, hw⟩, hwx⟩
  · intro W hw
    obtain ⟨Z, hz⟩ := mem_iUnion.mp hw
    exact hC Z W hz

theorem sign_cells (n : ℕ) (P : Finset (MvPolynomial (Fin n) ℝ)) :
    ∃ A : PreconnectedCover (univ : Set (Fin n → ℝ)),
      ∀ Z ∈ A.sets, ∀ p ∈ P, ∀ x ∈ Z, ∀ y ∈ Z,
        SignType.sign (eval x p) = SignType.sign (eval y p) := by
  classical
  induction n with
  | zero =>
    refine ⟨⟨{univ}, finite_singleton _, fun _ _ => subset_univ _, ?_,
      fun x _ => ⟨univ, mem_singleton _, mem_univ _⟩⟩, ?_⟩
    · rintro Z hZ
      rw [mem_singleton_iff.mp hZ]
      exact isPreconnected_univ
    · intro _ _ _ _ x _ y _
      rw [Subsingleton.elim x y]
  | succ n ih =>
    obtain ⟨a, ha⟩ := quasiMonicShear n (P.filter (· ≠ 0)) fun p hp => (Finset.mem_filter.mp hp).2
    let Q := (P.filter (· ≠ 0)).image (shear a)
    have hQ : ∀ q ∈ Q, IsQuasiMonic q := by
      rintro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact ha p hp
    obtain ⟨A, hA⟩ := lift_cells Q hQ ih
    let e := shearHomeomorph a
    refine ⟨A.map e e.continuous.continuousOn (by rw [image_univ, e.surjective.range_eq]), ?_⟩
    rintro _ ⟨Z, hz, rfl⟩ p hp _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    by_cases h : p = 0
    · simp [h]
    have hq : shear a p ∈ Q := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, h⟩)
    have hi := hA Z hz _ hq x hx y hy
    rw [eval_shear, eval_shear] at hi
    exact hi

theorem exists_real {I : Type*} [Finite I] (P : Set (MvPolynomial I ℝ)) :
    Nonempty (PreconnectedCover {x : I → ℝ | ∀ p ∈ P, eval x p = 0}) := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨Q, hQ⟩ := (IsNoetherian.noetherian (Ideal.span P) : (Ideal.span P).FG)
  have hspan : Ideal.span (Q : Set (MvPolynomial I ℝ)) = Ideal.span P := hQ
  let e := Fintype.equivFin I
  let f := fun y : Fin (Fintype.card I) → ℝ => y ∘ e
  have hf : Continuous f := continuous_pi fun _ => continuous_apply _
  let S := {x : I → ℝ | ∀ p ∈ P, eval x p = 0}
  have hs : S = {x : I → ℝ | ∀ p ∈ Q, eval x p = 0} := by
    have he := congrArg (MvPolynomial.zeroLocus ℝ) hspan.symm
    rw [zeroLocus_span, zeroLocus_span] at he
    exact he
  obtain ⟨A, ha⟩ := sign_cells _ (Q.image (rename e))
  let B := {Z ∈ A.sets | Z ⊆ f ⁻¹' S}
  have covers : ∀ x ∈ f ⁻¹' S, ∃ Z ∈ B, x ∈ Z := by
    intro x hx
    obtain ⟨Z, hz, hxz⟩ := A.covers x (mem_univ _)
    refine ⟨Z, ⟨hz, ?_⟩, hxz⟩
    intro y hy
    rw [mem_preimage, hs] at hx ⊢
    intro p hp
    have h := ha Z hz _ (Finset.mem_image_of_mem _ hp) x hxz y hy
    rw [eval_rename, eval_rename, hx p hp, sign_zero, eq_comm, sign_eq_zero_iff] at h
    exact h
  let C : PreconnectedCover (f ⁻¹' S) :=
    ⟨B, A.finite.subset (fun _ h => h.1), fun _ h => h.2, fun _ h => A.connected _ h.1, covers⟩
  have surj : Function.Surjective f := fun x => ⟨x ∘ e.symm, by funext i; simp [f]⟩
  exact ⟨C.map f hf.continuousOn (image_preimage_eq _ surj)⟩

/-- The real algebraic locus of any system of polynomial equations in
finitely many coordinates has a finite preconnected cover. -/
def real {I : Type*} [Finite I] (P : Set (MvPolynomial I ℝ)) :
    PreconnectedCover {x : I → ℝ | ∀ p ∈ P, eval x p = 0} :=
  (exists_real P).some

end PreconnectedCover
end Langlands.Endoscopy.GeometricTransfer
