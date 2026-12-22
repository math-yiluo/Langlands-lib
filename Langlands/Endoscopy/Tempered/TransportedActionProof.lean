import Langlands.Endoscopy.Tempered.TransportedActionStatement
import Langlands.Endoscopy.Tempered.FactorModelProof

/-! # Integrating a sum of restricted inductions at the specified Haar measure -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Simultaneous HarmonicAnalysis MeasureTheory

universe u v w i g r o a x c G V f h b t

private theorem coordinates {Z : Type t} [AddCommGroup Z] [Module ℂ Z] (A : finiteRankEnd Z) :
    ∃ (n : ℕ) (v : Fin n → Z) (l : Fin n → Z →ₗ[ℂ] ℂ),
      (∀ i j, l i (v j) = if i = j then 1 else 0) ∧
      ∀ z, A.val z = ∑ j, l j (A.val z) • v j := by
  let U := A.val.range
  let : FiniteDimensional ℂ U := (mem_finiteRankEnd_iff A.val).mp A.property
  let B := Module.finBasis ℂ U
  obtain ⟨p, hp⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  have h (z : U) : p (U.subtype z) = z := LinearMap.congr_fun hp z
  refine ⟨_, fun j => U.subtype (B j), fun j => B.coord j ∘ₗ p, ?_, ?_⟩
  · intro i j
    simp only [LinearMap.comp_apply, h, Module.Basis.coord_apply, B.repr_self,
      Finsupp.single_apply, eq_comm]
  · intro z
    let x : U := A.val.rangeRestrict z
    change U.subtype x = ∑ j, B.coord j (p (U.subtype x)) • U.subtype (B j)
    rw [h]
    simpa only [map_sum, map_smul, Module.Basis.coord_apply] using
      congrArg U.subtype (B.sum_repr x).symm

section
variable {F : Type f} {S : Space.{G,f} F}
    {J : Type b} [Fintype J] {Z : J → Type t} [∀ j, AddCommGroup (Z j)] [∀ j, Module ℂ (Z j)]

private theorem sumAction (ρ : ∀ j, Representation ℂ S.G (Z j))
    (R : ∀ j, Module.End ℂ (Z j)) (A : ∀ j, F → finiteRankEnd (Z j))
    (hr : ∀ j y z, R j (ρ j y z) = ρ j y (R j z))
    (hi : ∀ j f z (ℓ : Z j →ₗ[ℂ] ℂ),
      Integrable (fun y => S.eval f y * ℓ (ρ j y z)) S.μ ∧
      ℓ ((A j f).val z) = ∫ y, S.eval f y * ℓ (ρ j y z) ∂S.μ) :
    ∃ (M : Model.{G,max b t,f} S) (t : M.V ≃ₗ[ℂ] (∀ j, Z j)),
      (∀ y v j, t (M.π y v) j = ρ j y (t v j)) ∧
      (∀ v j, t (M.R v) j = R j (t v j)) ∧
      ∀ f v (ℓ : M.V →ₗ[ℂ] ℂ), ℓ (M.action f v) = ∫ y, S.eval f y * ℓ (M.π y v) ∂S.μ := by
  let π : Representation ℂ S.G (∀ j, Z j) := {
    toFun := fun y => LinearMap.piMap (fun j => ρ j y)
    map_one' := by simp only [map_one]; rfl
    map_mul' := by intros; simp only [map_mul]; rfl }
  let D := LinearMap.piMap R
  let U (f : F) := LinearMap.piMap (fun j => (A j f).val)
  have hfinite (f) : D.comp (U f) ∈ finiteRankEnd (∀ j, Z j) := by
    obtain ⟨T, he, -⟩ := finiteRankPi (Z := Z) (fun j => A j f)
    change D.comp (LinearMap.piMap _) ∈ _
    rw [← he]
    exact T.property.comp_left D
  choose n v l hc hm using fun f => coordinates ⟨D.comp (U f), hfinite f⟩
  have hi' (f : F) (z : ∀ j, Z j) (ℓ : (∀ j, Z j) →ₗ[ℂ] ℂ) :
      Integrable (fun y => S.eval f y * ℓ (π y z)) S.μ ∧
      ℓ (U f z) = ∫ y, S.eval f y * ℓ (π y z) ∂S.μ := by
    let L (j : J) := ℓ ∘ₗ LinearMap.single ℂ Z j
    have split (x : ∀ j, Z j) : ℓ x = ∑ j, L j (x j) := by
      simpa only [L, LinearMap.comp_apply, LinearMap.single_apply, map_sum] using congrArg ℓ (LinearMap.sum_single_apply Z x).symm
    have he : (fun y => S.eval f y * ℓ (π y z)) =
        fun y => ∑ j, S.eval f y * L j (ρ j y (z j)) := by
      funext y
      rw [split, Finset.mul_sum]
      rfl
    rw [he]
    have h (j : J) (_ : j ∈ Finset.univ) := (hi j f (z j) (L j)).1
    refine ⟨integrable_finsetSum _ h, ?_⟩
    rw [integral_finsetSum _ h, split]
    exact Finset.sum_congr rfl fun j _ => (hi j f (z j) (L j)).2
  have hcomm (y : S.G) : D.comp (π y) = (π y).comp D := by
    apply LinearMap.ext
    intro z
    funext j
    exact hr j y (z j)
  let M : Model S := ⟨(∀ j, Z j), π, D, hcomm, U, n, v, l, hc, hm,
    fun f i z => (hi' f z (l f i ∘ₗ D)).1, fun f i z => (hi' f z (l f i ∘ₗ D)).2⟩
  exact ⟨M, LinearEquiv.refl ℂ _, fun _ _ _ => rfl, fun _ _ => rfl, fun f z ℓ => (hi' f z ℓ).2⟩

private theorem resolution {Y : Type V} [AddCommGroup Y] [Module ℂ Y]
    (t : Y ≃ₗ[ℂ] (∀ j, Z j)) (R : Module.End ℂ Y) (D : ∀ j, Module.End ℂ (Z j))
    (A : F → Module.End ℂ Y) (B : ∀ j, F → Module.End ℂ (Z j))
    (hr : ∀ x j, t (R x) j = D j (t x j)) (ha : ∀ f x j, t (A f x) j = B j f (t x j)) :
    ∃ (inc : ∀ j, Z j →ₗ[ℂ] Y) (pr : ∀ j, Y →ₗ[ℂ] Z j),
      (∑ j, inc j ∘ₗ pr j = LinearMap.id) ∧ (∀ j x, pr j (R (inc j x)) = D j x) ∧
      ∀ j f x, A f (inc j x) = inc j (B j f x) := by
  let inc (j) := t.symm.toLinearMap ∘ₗ LinearMap.single ℂ Z j
  let pr (j) := LinearMap.proj j ∘ₗ t.toLinearMap
  refine ⟨inc, pr, ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro v
    rw [LinearMap.sum_apply]
    change (∑ j, t.symm (Pi.single j (t v j))) = v
    rw [← map_sum, LinearMap.sum_single_apply Z, t.symm_apply_apply]
  · intro j z
    change t (R (t.symm (Pi.single j z))) j = _
    rw [hr, t.apply_symm_apply, Pi.single_eq_same]
  · intro j f z
    apply t.injective
    funext i
    change t (A f (t.symm (Pi.single j z))) i = t (t.symm (Pi.single j (B j f z))) i
    rw [ha, t.apply_symm_apply, t.apply_symm_apply]
    by_cases hi : i = j
    · subst i
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, map_zero]

private theorem byDual {Y : Type t} [AddCommGroup Y] [Module ℂ Y] {x y : Y}
    (h : ∀ l : Y →ₗ[ℂ] ℂ, l x = l y) : x = y := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  rw [map_sub, h, sub_self]

private theorem scaledCommutes {Y : Type t} [AddCommGroup Y] [Module ℂ Y]
    (D B : Module.End ℂ Y) (w : ℂ) (z : Y) (h : D (B z) = B (D z)) :
    (w • D) (B z) = B ((w • D) z) := by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, h]

end

namespace TablePlace
variable {P : TablePlace.{u,v,w,i,g,r,o,a}} {F : Type f} {S : Space.{G,f} F}

private abbrev integrated (P : TablePlace.{u,v,w,i,g,r,o,a}) (j : P.residualOcc)
    (h : SchwartzBruhat P.H) : finiteRankEnd (P.occurrenceSpace j) :=
  let d := (P.B.packet P.p.residual).toSupport j
  Character.finiteRankIntegratedAction (P.B.group P.x).haar (P.R.ind P.p d) (P.R.adm P.p d) (P.extend h)

private theorem pullbackGeneral {B : Type g} [Group B] [TopologicalSpace B]
    [IsTopologicalGroup B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
    (H : Subgroup B) (hH : IsOpen (H : Set B)) [MeasurableSpace H] [BorelSpace H]
    (μ : Measure B) [μ.IsHaarMeasure] (e : S.G ≃ₜ* H)
    (he : Measure.map e S.μ = μ.comap ((↑) : H → B))
    (f : F) (h : SchwartzBruhat H) (hf : ∀ y, S.eval f y = h (e y))
    {Z : Type t} [AddCommGroup Z] [Module ℂ Z] (ρ : Representation ℂ B Z) (hρ : IsSmooth ρ)
    (z : Z) (ℓ : Z →ₗ[ℂ] ℂ) :
    Integrable (fun y => S.eval f y * ℓ (ρ (e y).val z)) S.μ ∧
    ℓ (Hecke.integratedAction μ ρ hρ (cosetTest H hH 1 h) z) =
      ∫ y, S.eval f y * ℓ (ρ (e y).val z) ∂S.μ := by
  have hc : Continuous (fun y => ℓ (ρ y z)) :=
    ((Hecke.orbitMap_locallyConstant ρ (hρ z)).comp ℓ).continuous
  constructor
  · exact ((S.continuous f).mul (hc.comp (continuous_subtype_val.comp (map_continuous e)))).integrable_of_hasCompactSupport
      (S.compact f).mul_right
  · change ℓ (Hecke.integratedAction μ ρ hρ
      (Hecke.TestFunction.leftTranslate 1 (SchwartzBruhat.extendZero hH h)) z) = _
    rw [Hecke.TestFunction.leftTranslate_one, Hecke.integratedAction_dual]
    let K := fun y => SchwartzBruhat.extendZero hH h y * ℓ (ρ y z)
    have hk : (H : Set B).indicator K = K := by
      funext y
      by_cases hy : y ∈ (H : Set B)
      · exact Set.indicator_of_mem hy K
      · rw [Set.indicator_of_notMem hy]
        simp only [K, SchwartzBruhat.extendZero_apply_of_not_mem hH h hy, zero_mul]
    have hK : Continuous K := (SchwartzBruhat.extendZero hH h).locallyConstant.continuous.mul hc
    change ∫ y, K y ∂μ = _
    rw [← hk, ← BaseChange.integral_comap_subtypeVal H hH μ K]
    change ∫ y : H, K y.val ∂(μ.comap ((↑) : H → B)) = _
    rw [← he, integral_map (μ := S.μ) (f := fun y : H => K y.val)
      (map_continuous e).measurable.aemeasurable
      (hK.comp continuous_subtype_val).aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    change SchwartzBruhat.extendZero hH h (e y).val * ℓ (ρ (e y).val z) = S.eval f y * ℓ (ρ (e y).val z)
    rw [hf]
    rw [SchwartzBruhat.extendZero_apply_of_mem hH h (e y).property]
    rfl

private theorem pullback (e : S.G ≃ₜ* P.H) (he : Measure.map e S.μ = P.haar)
    (f : F) (h : SchwartzBruhat P.H) (hf : ∀ y, S.eval f y = h (e y))
    (j : P.residualOcc) (z : P.occurrenceSpace j) (ℓ : P.occurrenceSpace j →ₗ[ℂ] ℂ) :
    Integrable (fun y => S.eval f y * ℓ (restrictedInd P.R P.p j (e y) z)) S.μ ∧
    ℓ ((P.integrated j h).val z) = ∫ y, S.eval f y * ℓ (restrictedInd P.R P.p j (e y) z) ∂S.μ := by
  let d := (P.B.packet P.p.residual).toSupport j
  exact pullbackGeneral P.H (P.B.group P.x).identity.isOpen (P.B.group P.x).haar e he f h hf
    (P.R.ind P.p d) (P.R.adm P.p d).1 z ℓ

private theorem existsModel (e : S.G ≃ₜ* P.H) (he : Measure.map e S.μ = P.haar)
    (hp : ∀ f, ∃ h : SchwartzBruhat P.H, ∀ y, S.eval f y = h (e y)) :
    ∃ M : Model.{G,max g r o,f} S, P.OnOccurrences e M := by
  choose h hh using hp
  let ρ (j : P.residualOcc) : Representation ℂ S.G (P.occurrenceSpace j) :=
    (restrictedInd P.R P.p j).comp e.toMonoidHom
  let w := (↑(P.B.C.kind (P.B.P P.x).group).index : ℂ)⁻¹
  let R (j : P.residualOcc) := w • occurrenceMap P.R P.p P.z j
  have hr (j y z) : R j (ρ j y z) = ρ j y (R j z) := by
    let d := (P.B.packet P.p.residual).toSupport j
    exact scaledCommutes (occurrenceMap P.R P.p P.z j) (ρ j y) w z
      (Representation.IntertwiningMap.isIntertwining _ _ (P.R.selfMap P.p P.z d) (e y).val z)
  obtain ⟨M, t, hπ, hR, ha⟩ := sumAction (S := S) (Z := P.occurrenceSpace) ρ R
    (fun j f => P.integrated j (h f)) hr (fun j f => pullback e he f (h f) (hh f) j)
  exact ⟨M, ⟨t, hπ, hR⟩, ha⟩

private theorem transport {M : Model.{G,V,f} S} (e : S.G ≃ₜ* P.H) (he : Measure.map e S.μ = P.haar)
    (t : M.V ≃ₗ[ℂ] (∀ j, P.occurrenceSpace j))
    (hπ : ∀ y v j, t (M.π y v) j = restrictedInd P.R P.p j (e y) (t v j))
    (ha : ∀ f v (ℓ : M.V →ₗ[ℂ] ℂ), ℓ (M.action f v) = ∫ y, S.eval f y * ℓ (M.π y v) ∂S.μ)
    (f : F) (h : SchwartzBruhat P.H) (hf : ∀ y, S.eval f y = h (e y))
    (v : M.V) (j : P.residualOcc) :
    t (M.action f v) j = (P.integrated j h).val (t v j) := by
  apply byDual
  intro ℓ
  let l := ℓ ∘ₗ (LinearMap.proj j ∘ₗ t.toLinearMap)
  refine (ha f v l).trans (Eq.trans ?_ (pullback e he f h hf j (t v j) ℓ).2.symm)
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change S.eval f y * ℓ (t (M.π y v) j) = _
  exact congrArg (fun z => S.eval f y * ℓ z) (hπ y v j)

private theorem blocks {X : Type x} {N : Lifts.{x,c} X} (D : Place.{x,c,G,V,f,h} N F) (k : X)
    (e : D.space.G ≃ₜ* P.H) (he : Measure.map e D.space.μ = P.haar)
    (ho : P.OnOccurrences e (localModel D k))
    (φ : SchwartzBruhat P.H → F) (hφ : ∀ f y, D.space.eval (φ f) y = outerAverage P.c f (e y)) :
    P.BlocksAt D k φ := by
  obtain ⟨⟨t, hπ, hR⟩, ha⟩ := ho
  let w := (↑(P.B.C.kind (P.B.P P.x).group).index : ℂ)⁻¹
  exact resolution (Z := P.occurrenceSpace) t (localModel D k).R
    (fun j => w • occurrenceMap P.R P.p P.z j) (fun f => (localModel D k).action (φ f))
    (fun j f => (P.integrated j (outerAverage P.c f)).val) hR
    (fun f => transport e he t hπ ha _ _ (hφ f))

end TablePlace

theorem transportedAction : TransportedActionStatement.{u,v,w,i,g,r,o,a,x,c,G,V,f,h} := by
  intro P F
  refine ⟨fun _ e => TablePlace.existsModel e, ?_⟩
  intro X N D k e he ho φ hφ
  have hB := TablePlace.blocks D k e he ho φ hφ
  refine ⟨hB, fun ψ hv hm => ?_⟩
  exact ⟨φ, ψ, _, _, hB, factorModel P.B _ P.pair.posPacket,
    factorModel P.B _ P.pair.negPacket, hv, hm⟩

end Langlands.Endoscopy.Tempered
