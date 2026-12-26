import Langlands.Stabilization.Coefficient.TwistedTwoCoefficient
import Langlands.Stabilization.Coefficient.TwistedTwoDatumProof
import Langlands.Stabilization.Coefficient.EvenGLCoefficientProof
import Langlands.Stabilization.Coefficient.EvenGLCentresProof
import Langlands.Stabilization.Coefficient.KerOneProof

/-! # Global data and coefficients for both families in twisted degree two -/

noncomputable section

namespace Langlands.Stabilization.Coefficient.TwistedTwo

open Endoscopy.Data Endoscopy.Parameter Multiplicative Topology TwistedTwoDatumProof
open scoped Classical

variable {F : Type} [Field F]
  (U : Subgroup (Gal(AlgebraicClosure F/F))) (hu : U.index = 2)
  (R : SimpleTwist (Gal(AlgebraicClosure F/F)) 2) (D : EndoscopicDatum R.L 1)
  (rep : Represents U R D)

/-- The rank one lattice with action through the nontrivial quadratic character. -/
def lattice : Representation ℤ (Gal(AlgebraicClosure F/F)) ℤ where
  toFun σ := if σ ∈ U then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    have h := Subgroup.mul_mem_iff_of_index_two hu (a := x) (b := y)
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp [hx, hy] at h ⊢ <;> simp [h]

lemma lattice_ker : (lattice U hu).ker = U := by
  ext σ
  change (if σ ∈ U then (1 : Module.End ℤ ℤ) else -1) = 1 ↔ σ ∈ U
  by_cases h : σ ∈ U
  · simp [h]
  simp only [h, ite_false, iff_false]
  intro he
  have := congrArg (fun f : Module.End ℤ ℤ => f 1) he
  norm_num at this

/-- Parameterization of the centre by the upper left entry. -/
def centreParam : ℂˣ ≃* centreH D := by
  let f : ℂˣ →* centreH D := (T R).codRestrict _ fun z => by
    rw [centre_eq R U D rep]
    exact (dual_iff R U D rep _).mpr ⟨z,rfl⟩
  refine MulEquiv.ofBijective f ⟨fun a b h => torus_inj (d_inj R (congrArg Subtype.val h)), ?_⟩
  intro z
  have hz := z.property.1
  obtain ⟨t,ht⟩ := (dual_iff R U D rep _).mp hz
  exact ⟨t,Subtype.ext ht⟩

lemma param_val (t : ℂˣ) : (centreParam U R D rep t).val = d R (torus t) := rfl

lemma param_cont : Continuous (centreParam U R D rep) :=
  ((d_cont R).comp continuous_torus).subtype_mk _

lemma inv_param_cont : Continuous (centreParam U R D rep).symm := by
  apply Units.isEmbedding_val₀.isInducing.continuous_iff.mpr
  let i : Fin R.L.n := finSumFinEquiv (.inl (0 : Fin 2))
  have hc : Continuous (fun z : centreH D => z.val.val i i) :=
    (Units.continuous_val.comp continuous_subtype_val).matrix_elem i i
  convert hc using 1
  funext z
  obtain ⟨t,rfl⟩ := (centreParam U R D rep).surjective z
  rw [Function.comp_apply, MulEquiv.symm_apply_apply]
  change (t : ℂ) = (d R (torus t)).val i i
  exact (upper_entry R 0 0 (torus t)).symm

def evalT : centreH D ≃* (Multiplicative ℤ →* ℂˣ) :=
  (centreParam U R D rep).symm.trans
    { toEquiv := zpowersHom ℂˣ
      map_mul' := by
        intro a b
        apply MonoidHom.ext
        intro m
        simp [zpowersHom_apply, mul_zpow] }

lemma eval_param (t : ℂˣ) (m : ℤ) :
    evalT U R D rep (centreParam U R D rep t) (ofAdd m) = t ^ m := by
  change zpowersHom ℂˣ ((centreParam U R D rep).symm (centreParam U R D rep t)) _ = _
  rw [MulEquiv.symm_apply_apply, zpowersHom_apply]; rfl

lemma eval_inducing : IsInducing (fun z : centreH D => fun m : ℤ => evalT U R D rep z (ofAdd m)) := by
  let g : (ℤ → ℂˣ) → centreH D := fun f => centreParam U R D rep (f 1)
  have hg : Continuous g := (param_cont U R D rep).comp (continuous_apply 1)
  refine IsInducing.of_comp ?_ hg ?_
  · apply continuous_pi
    intro m
    exact (inv_param_cont U R D rep).zpow m
  · have he : g ∘ (fun z : centreH D => fun m : ℤ => evalT U R D rep z (ofAdd m)) = id := by
      funext z
      obtain ⟨t,rfl⟩ := (centreParam U R D rep).surjective z
      simp [g,eval_param]
    rw [he]
    exact IsInducing.id

variable (ho : IsOpen (U : Set (Gal(AlgebraicClosure F/F))))

/-- A centre model for the endoscopic torus, over the given projection. -/
def torusModel (p : Gal(AlgebraicClosure F/F) →* Gal(AlgebraicClosure F/F))
    (hp : p = MonoidHom.id _) : CentreModel p D.group (centreH D) where
  M := ℤ
  ρ := lattice U hu
  smooth := by rw [lattice_ker]; exact ho
  eval := evalT U R D rep
  inducing := eval_inducing U R D rep
  action := by
    rintro ⟨g,w⟩ hg x
    obtain ⟨a,rfl⟩ := (rep.2.2 _ _).mp hg
    obtain ⟨t,rfl⟩ := (centreParam U R D rep).surjective x
    by_cases hw : w ∈ U
    · refine ⟨centreParam U R D rep t, ?_, ?_⟩
      · change d R (torus t) = d R (torus a * (if w ∈ U then 1 else reflection)) *
          d R (torus t) * (d R (torus a * (if w ∈ U then 1 else reflection)))⁻¹
        rw [ite_eq_left hw, mul_one, eq_mul_inv_iff_mul_eq, ← map_mul, ← map_mul,
          ← map_mul, ← map_mul, mul_comm a t]
      · intro m; simp [hp,lattice,hw]
    · refine ⟨centreParam U R D rep t⁻¹, ?_, ?_⟩
      · change d R (torus t⁻¹) = d R (torus a * (if w ∈ U then 1 else reflection)) *
          d R (torus t) * (d R (torus a * (if w ∈ U then 1 else reflection)))⁻¹
        rw [ite_eq_right hw, eq_mul_inv_iff_mul_eq, ← map_mul, ← map_mul,
          mul_assoc (torus a), reflect_torus, ← mul_assoc, ← mul_assoc,
          ← map_mul, ← map_mul, mul_comm a t⁻¹]
      · intro m
        rw [eval_param, eval_param, hp]
        simp [lattice,hw]

variable [NumberField F]

include rep hu ho in
lemma coordinates_exist (A : GlobalData F R.D) (ha : EvenGLCoordinates R A)
    (he : D.IsElliptic) : ∃ B : GlobalData F D, Coordinates U R D B := by
  obtain ⟨hp,hg,_,e,_,hs,_,hneg,hsp⟩ := ha
  let B : GlobalData F D :=
    { elliptic := he
      cocycle := A.cocycle
      projection := A.projection
      continuous := A.continuous
      dense := A.dense
      G := A.G
      H := torusModel U hu R D rep ho A.projection hp
      pull := A.pull
      twist := A.twist
      θ := A.θ
      descends := A.descends
      semisimple := A.semisimple }
  refine ⟨B, hp, hg, lattice_ker U hu, e, LinearEquiv.refl ℤ ℤ, hs, ?_, ?_, hneg, hsp⟩
  · intro z
    obtain ⟨t,rfl⟩ := (centreParam U R D rep).surjective z
    change d R (torus (evalT U R D rep (centreParam U R D rep t) (ofAdd 1))) = d R (torus t)
    rw [eval_param, zpow_one]
  · intro σ hσ m
    change lattice U hu σ m = -m
    simp [lattice,hσ]

lemma torus_values (hker : KerOneStatement) (B : GlobalData F D) (hc : Coordinates U R D B)
    (hU : U.index = 2) (hk : componentOrder (kappaG R.L) = 2)
    (hb : barredCentreOrder D = 1) (hout : Nat.card D.Out = 2) : Values (R := R) B 2 (1/4) := by
  have hG : B.G.kernelOrder = 1 := by
    have htriv : Subsingleton (Gal(AlgebraicClosure F/F) ⧸ B.G.ρ.ker) := by
      have hcard : Nat.card (Gal(AlgebraicClosure F/F) ⧸ B.G.ρ.ker) = 1 := by
        rw [← Subgroup.index_eq_card,hc.2.1, Subgroup.index_top]
      obtain ⟨a,ha⟩ := Nat.card_eq_one_iff_exists.mp hcard
      exact ⟨fun x y => (ha x).trans (ha y).symm⟩
    have hsub := (hker B.G.ρ B.G.smooth).2 (by infer_instance)
    exact Nat.card_eq_one_iff_exists.mpr ⟨0, fun _ => Subsingleton.elim _ _⟩
  have hH : B.H.kernelOrder = 1 := by
    have hcard : Nat.card (Gal(AlgebraicClosure F/F) ⧸ B.H.ρ.ker) = 2 := by
      rw [← Subgroup.index_eq_card, hc.2.2.1, hU]
    have hsub := (hker B.H.ρ B.H.smooth).2 (isCyclic_of_prime_card hcard)
    exact Nat.card_eq_one_iff_exists.mpr ⟨0, fun _ => Subsingleton.elim _ _⟩
  have hK : k B = 1 := by rw [k, hG, hH]; norm_num
  refine ⟨hG,hH,hK,hk,hb,hout,?_⟩
  rw [arthurCoefficient, hk, hK, hb, hout]
  norm_num

/-- Assemble the two coefficient computations using the even symplectic calculation
and vanishing of the localization kernel for cyclic action. -/
theorem of_evenGL (hev : EvenGLCoefficientStatement) (hcent : EvenGLCentresStatement)
    (hker : KerOneStatement) : TwistedTwoCoefficientStatement := by
  intro K _ _
  obtain ⟨⟨R₀,_,hR₀,_⟩, hval⟩ := hev.2.1 K
  refine ⟨⟨R₀,hR₀⟩, ?_⟩
  intro R hR
  obtain ⟨A,hA⟩ := hcent K 2 (by decide) (by decide) R hR
  have hsimple (B : GlobalData K R.D) (hB : EvenGLCoordinates R B) : Values (R := R) B 1 (1/2) := by
    obtain ⟨g,h,_,_,_,k,κ,b,o,_,_,v,_⟩ := hval R hR B hB
    exact ⟨g,h,k,κ,b,o,v⟩
  refine ⟨⟨⟨A,hA⟩,hsimple⟩, ?_⟩
  intro U hu ho
  obtain ⟨hex,hD⟩ := twistedTwoDatum U hu ho R hR.1 hR.2
  refine ⟨hex, ?_⟩
  intro D rep
  obtain ⟨he,_,_,hb,_,_,hout⟩ := hD D rep
  exact ⟨coordinates_exist U hu R D rep ho A hA he,
    fun B hc => torus_values U R D hker B hc hu (hsimple A hA).2.2.2.1 hb hout⟩

end Langlands.Stabilization.Coefficient.TwistedTwo

namespace Langlands.Stabilization.Coefficient

/-- Arthur (3.2.6) on both kinds of elliptic representative of §1.2 in degree two. -/
theorem twistedTwoCoefficient : TwistedTwoCoefficientStatement :=
  TwistedTwo.of_evenGL evenGLCoefficient evenGLCentres kerOneFacts

end Langlands.Stabilization.Coefficient
