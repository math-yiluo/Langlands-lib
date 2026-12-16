import Langlands.Endoscopy.Real.RealEllipticProjectionStatement
import Langlands.Endoscopy.Real.RealTorusCentralizerProof
import Langlands.Endoscopy.Real.RealTorusLiftProof
import Langlands.Endoscopy.Real.RealTorusProof
import Langlands.Endoscopy.Real.RealDiscreteDiscriminantProof
import Langlands.Endoscopy.Real.OrthogonalBlockExistenceProof
import Langlands.Weil.CommutingSemisimplicityProof

/-! # The spectral endoscopic subgroup of a real even orthogonal parameter -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Weil.Archimedean RealWeil Parameter EllipticInvolution EllipticComponent
  EllipticPlanes EllipticBlockWeil EllipticProjection Langlands.QuadraticForm

namespace EllipticSpectral

variable {m : ℕ} {χ : RealWeil →* ℤˣ} {r : PairSigns m}
  {η : EllipticBlockWeil.Lift r χ} {f : EllipticLift m χ}

abbrev Ambient (m : ℕ) (χ : RealWeil →* ℤˣ) := dual m ⋊[EvenOrthogonal.twist m χ] RealWeil

def chart (g : dual m) := g.val.val.trans (torusPairs m)

def push (g : dual m) (u : Space m ℂ → Space m ℂ) (x : Pairs m) :=
  chart g (u ((chart g).symm x))

theorem push_injective (g : dual m) : Function.Injective (push g) := by
  intro a b h
  funext x
  apply (chart g).injective
  simpa only [push, LinearEquiv.symm_apply_apply] using congrFun h (chart g x)

theorem pairing_chart (g : dual m) (v w : Space m ℂ) :
    pairing m (1 : ℂˣ) v w = cross (chart g v) (chart g w) := by
  have h : pairing m (1 : ℂˣ) (g.val.val v) (g.val.val w) = pairing m 1 v w := g.val.property v w
  rw [← h, cross, Fintype.sum_option]
  simp only [pairing, chart, LinearEquiv.trans_apply, torusPairs, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, Units.val_one]
  ring

/-- The dual centralizer in the standard representation with its pointwise topology. -/
def commutant (s : full m (1 : ℂˣ)) : Set (Space m ℂ → Space m ℂ) :=
  {u | ∃ g : dual m, Commute s g.val ∧ u = g.val.val}

def identityPart (s : full m (1 : ℂˣ)) := connectedComponentIn (commutant s) id

def Matches (s : full m (1 : ℂˣ)) (g : dual m) (r : PairSigns m) : Prop :=
  ∀ v, chart g (s.val v) = EllipticInvolution.twist r (chart g v)

/-- In the parameter's own coordinates, take the product of the neutral dual
centralizer with the parameter image. -/
def subgroupSet (φ : OrthogonalSection m χ) (s : full m (1 : ℂˣ)) : Set (Ambient m χ) :=
  {z | ∃ d : dual m, (fun v => d.val.val v) ∈ identityPart s ∧
    z = SemidirectProduct.inl d * φ.val z.right}

end EllipticSpectral

open EllipticSpectral

/-- Transport the neutral dual centralizer to the twisted sign coordinates. -/
def RealEllipticSpectralStatement : Prop :=
  ∀ (m : ℕ) (s : full m (1 : ℂˣ)) (g : dual m) (r : PairSigns m), Matches s g r →
    push g '' identityPart s = neutral r

namespace EllipticSpectral

variable {m : ℕ} {χ : RealWeil →* ℤˣ} {r : PairSigns m}
  {η : EllipticBlockWeil.Lift r χ} {f : EllipticLift m χ} {s : full m (1 : ℂˣ)} {g : dual m}
  {φ : OrthogonalSection m χ}

theorem sign_action (hf : IsEllipticLift f) (he : EllipticEquivariant f) (r : PairSigns m)
    (v : Space m ℂ) :
    torusPairs m ((assemble m 1 (hf.signExtension he (r,-1))).val v) =
      EllipticInvolution.twist r (torusPairs m v) := by
  have h (t : EllipticDual m) (u : Space m ℂ) :
      torusPairs m ((hf.dualMap t).val.val u) = scale t (torusPairs m u) := by
    have hh := congrFun (act_inl hf t) (torusPairs m u)
    rw [act, LinearEquiv.symm_apply_apply, ← hf.inl_dualMap] at hh
    change torusPairs m (((hf.dualMap t).val * component m 1 (χ 1)).val u) = _ at hh
    rw [map_one, map_one, mul_one] at hh
    exact hh
  have hε : torusPairs m ((component m (1 : ℂˣ) (-1)).val v) = lastSwap m (torusPairs m v) := by
    funext i
    cases i <;> simp [component, epsilon, EvenOrthogonal.reflect, torusPairs, lastSwap, sub_eq_add_neg]
  change torusPairs m ((hf.dualMap (ellipticSigns m r)).val.val
    ((component m (1 : ℂˣ) (-1)).val v)) = _
  rw [h, hε]
  rfl

theorem match_outer (hf : IsEllipticLift f) (he : EllipticEquivariant f)
    (h : HasTorusCentralizer φ hf he g) (a : fullParameterCentralizer φ.toFull)
    (ha : parameterComponent φ.toFull a = -1) : ∃ r : PairSigns m, Matches a.val g r := by
  obtain ⟨E,hE⟩ := h
  obtain ⟨⟨r,b⟩,rfl⟩ := E.surjective a
  have hb : b = -1 := (hE (r,b)).2.symm.trans ha
  subst b
  refine ⟨r,fun v => ?_⟩
  have hv := congrArg (fun u : full m (1 : ℂˣ) => torusPairs m (u.val v)) (hE (r,-1)).1
  exact hv.trans (sign_action hf he r (g.val.val v))

/-- Return the map in the sign model to the original parameter basis. -/
def embedding (g : dual m) (η : EllipticBlockWeil.Lift r χ) : EllipticBlockWeil.Lift r χ :=
  (MulAut.conj (SemidirectProduct.inl g : Ambient m χ)⁻¹).toMonoidHom.comp η

theorem embedding_eq (g : dual m) (η : EllipticBlockWeil.Lift r χ) (z : Factors r × RealWeil) :
    (SemidirectProduct.inl g : Ambient m χ) * embedding g η z = η z * SemidirectProduct.inl g := by
  change _ * ((SemidirectProduct.inl g)⁻¹ * η z * (SemidirectProduct.inl g)⁻¹⁻¹) = _
  rw [inv_inv, ← mul_assoc, mul_inv_cancel_left]

theorem embedding_right (g : dual m) (hη : IsBlockMap η) (z : Factors r × RealWeil) :
    (embedding g η z).right = z.2 := by
  have h := congrArg SemidirectProduct.right (embedding_eq g η z)
  simpa [hη.2.1] using h

theorem push_embedding (g : dual m) (η : EllipticBlockWeil.Lift r χ) (z : Factors r × RealWeil) :
    push g (standard m χ (embedding g η z)).val = act χ (η z) := by
  have he := congrArg (standard m χ) (embedding_eq g η z)
  have hg : standard m χ (SemidirectProduct.inl g) = g.val := by
    change g.val * component m 1 (χ 1) = g.val
    rw [map_one, map_one, mul_one]
  rw [map_mul, map_mul, hg] at he
  funext x
  obtain ⟨v,rfl⟩ := (chart g).surjective x
  rw [push, LinearEquiv.symm_apply_apply, act, chart, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact congrArg (fun u : full m (1 : ℂˣ) => torusPairs m (u.val v)) he

/-- Image on the dual group in the original standard representation. -/
theorem image_identity (hs : RealEllipticSpectralStatement) (hi : RealEllipticInvolutionStatement)
    (hc : ComplexOrthogonalConnectedStatement.{0}) (h : Matches s g r) (hη : IsBlockMap η) :
    Set.range (fun b : Factors r => fun v => (standard m χ (embedding g η (b,1))).val v) =
      identityPart s := by
  apply Set.image_injective.mpr (push_injective g)
  rw [hs m s g r h, ← Set.range_comp]
  have he : (push g ∘ (fun b : Factors r => fun v => (standard m χ (embedding g η (b,1))).val v)) =
      (fun b : Factors r => act χ (η (b,1))) := funext fun b => push_embedding g η (b,1)
  rw [he, image hi hc hη]

/-- An embedding over the Weil group containing a given section is determined
as a subgroup by its fibre at one and the section. -/
theorem image_section {u : EllipticBlockWeil.Lift r χ} (hu : ∀ z, (u z).right = z.2)
    (hd : Set.range (fun b : Factors r => fun v => (standard m χ (u (b,1))).val v) = identityPart s)
    {k : Fin m → ℕ} (hp : u.comp (sourceParameter r k) = φ.val) :
    (u.range : Set (Ambient m χ)) = subgroupSet φ s := by
  have e (d : dual m) : standard m χ (SemidirectProduct.inl d) = d.val := by
    change d.val * component m 1 (χ 1) = d.val
    rw [map_one,map_one,mul_one]
  have t (w) : u (sourceParameter r k w) = φ.val w := DFunLike.congr_fun hp w
  ext z
  constructor
  · rintro ⟨⟨b,w⟩,rfl⟩
    let c := b * (sourceParameter r k w).1⁻¹
    let d := (u (c,1)).left
    have h : (SemidirectProduct.inl d : Ambient m χ) = u (c,1) :=
      SemidirectProduct.ext rfl (hu (c,1)).symm
    refine ⟨d, ?_, ?_⟩
    · rw [← hd]
      exact ⟨c,by simp only [← h,e]⟩
    · rw [h,hu,← t,← map_mul]
      exact congrArg u (Prod.ext (mul_inv_cancel_right _ _).symm (one_mul w).symm)
  · rintro ⟨d,hd',hz⟩
    rw [← hd] at hd'
    obtain ⟨b,hb⟩ := hd'
    have he : u (b,1) = SemidirectProduct.inl d := by
      apply EllipticProjection.ext (hu _)
      have hh : standard m χ (u (b,1)) = d.val :=
        Subtype.ext (LinearEquiv.ext (congrFun hb))
      funext x
      rw [act, act, hh, e]
    exact ⟨(b,1) * sourceParameter r k z.right, by rw [map_mul, he, t]; exact hz.symm⟩

theorem centralizes {s : fullParameterCentralizer φ.toFull} {z : Ambient m χ}
    (hz : z ∈ subgroupSet φ s.val) : Commute s.val (standard m χ z) := by
  obtain ⟨d, hd, he⟩ := hz
  obtain ⟨v,hv,hv'⟩ := connectedComponentIn_subset _ _ hd
  have h : d.val = v.val := Subtype.ext (LinearEquiv.ext (congrFun hv'))
  have hg : standard m χ (SemidirectProduct.inl d) = d.val := by
    change d.val * component m 1 (χ 1) = d.val
    rw [map_one,map_one,mul_one]
  rw [he, map_mul, hg, h]
  apply hv.mul_right
  exact (Subgroup.mem_centralizer_iff.mp s.property _ ⟨z.right,rfl⟩).symm

theorem factor {k : Fin m → ℕ} (hg : ∀ w, SemidirectProduct.inl g * φ.val w =
      f (shiftedSection k w) * SemidirectProduct.inl g)
    (hf : IsEllipticLift f) (hη : IsBlockMap η) (ha : StrictAnti k) (hp : ∀ i, 0 < k i) :
    (embedding g η).comp (sourceParameter r k) = φ.val := by
  apply MonoidHom.ext
  intro w
  apply mul_left_cancel (a := (SemidirectProduct.inl g : Ambient m χ))
  rw [MonoidHom.comp_apply, embedding_eq, hg]
  exact congrArg (· * SemidirectProduct.inl g) (DFunLike.congr_fun (hη.factor (hf.weights ha hp)) w)

theorem Matches.involution (h : Matches s g r) : s * s = 1 := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  apply (chart g).injective
  change chart g (s.val (s.val v)) = chart g v
  rw [h, h, twist_twice]

/-- For each outer centralizing element, the two odd blocks realize the
spectral subgroup, with the original parameter as the composite section. -/
theorem of_discrete (htr : RealEllipticSpectralStatement) (hi : RealEllipticInvolutionStatement)
    (hc : ComplexOrthogonalConnectedStatement.{0}) (hb : RealEllipticBlockWeilStatement)
    (φ : OrthogonalSection m χ) (hφ : IsL (k := .archimedean) (W := RealWeil) φ.toGL)
    (hfin : Finite φ.dualCentralizer) (a : fullParameterCentralizer φ.toFull)
    (ha : parameterComponent φ.toFull a = -1) :
    ∃ (r : PairSigns m) (k : Fin m → ℕ) (g : dual m) (η : EllipticBlockWeil.Lift r χ),
      StrictAnti k ∧ (∀ i, 0 < k i) ∧ Matches a.val g r ∧ a.val * a.val = 1 ∧
      IsBlockMap η ∧ Function.Injective (embedding g η) ∧ (∀ z, (embedding g η z).right = z.2) ∧
      (embedding g η).comp (sourceParameter r k) = φ.val ∧
      Set.range (fun b : Factors r => fun v => (standard m χ (embedding g η (b,1))).val v) =
        identityPart a.val ∧
      ((embedding g η).range : Set (Ambient m χ)) = subgroupSet φ a.val ∧
      ∀ z, Commute a.val (standard m χ (embedding g η z)) := by
  have hstable : φ.Stable := by
    let e := MulEquiv.ofBijective (assemble m (1 : ℂˣ)) (assemble_bijective m 1)
    let t := e.symm a.val
    have ht : t.right = -1 := ha
    refine ⟨t.left, ?_⟩
    rw [← ht]
    apply (((orthogonalSection m χ).2 φ).2.2.1 t).mp
    change e (e.symm a.val) ∈ _
    rw [e.apply_symm_apply]
    exact a.property
  obtain ⟨f,k,g,hf,he,_,hk,hp,hg,hz⟩ :=
    realTorusCentralizer.of_stable realTorusLift realTorus realDiscreteDiscriminant
      orthogonalBlockExistence commutingSemisimplicity realOddBlocks orthogonalBlockCentralizer
      φ hφ hfin hstable
  obtain ⟨r,hr⟩ := match_outer hf he hz a ha
  obtain ⟨_,⟨D⟩⟩ :=
    (orthogonalBlockExistence.realWeil orthogonalSection commutingSemisimplicity φ hφ).mp hfin
  obtain ⟨η,hη⟩ := hb m r χ (realDiscreteDiscriminant φ D)
  have hid := image_identity htr hi hc hr hη
  have hsec := factor hg hf hη hk hp
  have him := image_section (embedding_right g hη) hid hsec
  refine ⟨r,k,g,η,hk,hp,hr,hr.involution,hη,?_,embedding_right g hη,hsec,hid,him,?_⟩
  · exact (MulAut.conj (SemidirectProduct.inl g : Ambient m χ)⁻¹).injective.comp hη.1
  · intro z
    apply centralizes (s := a)
    rw [← him]
    exact ⟨z,rfl⟩

end EllipticSpectral

end Langlands.Endoscopy.Real
