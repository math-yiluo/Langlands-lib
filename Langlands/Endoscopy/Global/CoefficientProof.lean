import Langlands.Endoscopy.Global.Coefficient

/-! # Independence of `ι(G,G')` from the realized representative

`Setting.coefficientIndependence` proves `Setting.CoefficientIndependenceStatement`: two
realized representatives of a class of `E_ell(G)` have the same coefficient
`arthurCoefficient`. If `g` is an equivalence between the two data, conjugation by `g`

* fixes the fixed dual centre of `G` pointwise and carries the fixed centre, the dual centre,
  the automorphism group and the inner part of the automorphism group of the first datum onto
  those of the second, so the barred centre order and `|Out(G')|` agree;
* induces a Galois-equivariant isomorphism of the character modules of the two dual centres
  `Z(Ĝ')`, so the localization kernels `ker¹` have the same order and the ratio `k` agrees.

The factor `|π₀(κ_G)|` depends only on the ambient L-group. -/

noncomputable section

open CategoryTheory
open Langlands.ProfiniteCohomology Langlands.GaloisCohomology Langlands.Galois
open Langlands.Stabilization.Coefficient
open Langlands.Endoscopy.Data Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open Multiplicative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Global

namespace CoefficientProof

section Sha

variable {F : Type} [Field F]

local notation "Γ" => Gal(AlgebraicClosure F/F)

private theorem res_zero {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    (φ : P →ₜ* Γ) {A B : Rep.{0} ℤ Γ} [IsSmoothRep A] [IsSmoothRep B]
    (f : A ⟶ B) (x : cohomology A 1)
    (hx : ProfiniteCohomology.map φ (𝟙 (Rep.res (φ : P →* Γ) A)) 1 x = 0) :
    ProfiniteCohomology.map φ (𝟙 (Rep.res (φ : P →* Γ) B)) 1 (coeffMap f 1 x) = 0 := by
  rw [map_coeffMap, Category.comp_id, ← Category.id_comp ((Rep.resFunctor (φ : P →* Γ)).map f),
    ← cohomologyMap_map, hx, map_zero]

variable [NumberField F]

/-- A morphism of smooth modules maps the classes vanishing at every finite and every real
place to such classes. -/
theorem coeffMap_mem_absoluteSha {A B : Rep.{0} ℤ Γ} [IsSmoothRep A] [IsSmoothRep B]
    (f : A ⟶ B) {x : cohomology A 1} (hx : x ∈ absoluteSha (PlaceEmbeddings.standard F) A 1) :
    coeffMap f 1 x ∈ absoluteSha (PlaceEmbeddings.standard F) B 1 := by
  obtain ⟨hfin, hinf⟩ := (mem_absoluteSha _ _).mp hx
  apply (mem_absoluteSha _ _).mpr
  exact ⟨fun v => res_zero (decompositionHom _ ((PlaceEmbeddings.standard F).finite v))
    f x (hfin v), fun v hv => res_zero
      (decompositionHom _ ((PlaceEmbeddings.standard F).infinite v)) f x (hinf v hv)⟩

/-- Isomorphic smooth modules have localization kernels of the same order. -/
theorem card_absoluteSha_eq {A B : Rep.{0} ℤ Γ} [IsSmoothRep A] [IsSmoothRep B] (e : A ≅ B) :
    Nat.card (absoluteSha (PlaceEmbeddings.standard F) A 1) =
      Nat.card (absoluteSha (PlaceEmbeddings.standard F) B 1) :=
  Nat.card_congr
    { toFun := fun x => ⟨coeffMap e.hom 1 x.val, coeffMap_mem_absoluteSha e.hom x.property⟩
      invFun := fun y => ⟨coeffMap e.inv 1 y.val, coeffMap_mem_absoluteSha e.inv y.property⟩
      left_inv := fun x => Subtype.ext (by
        change (coeffMap e.hom 1 ≫ coeffMap e.inv 1) x.val = x.val
        rw [← coeffMap_comp, e.hom_inv_id, coeffMap_id]
        rfl)
      right_inv := fun y => Subtype.ext (by
        change (coeffMap e.inv 1 ≫ coeffMap e.hom 1) y.val = y.val
        rw [← coeffMap_comp, e.inv_hom_id, coeffMap_id]
        rfl) }

end Sha

section Coordinates

variable {F : Type} [Field F] {W : Type*} [Group W] {n : ℕ}
  {p : W →* Gal(AlgebraicClosure F/F)} {B : Subgroup (ComplexGL n × W)}
  {Z : Subgroup (ComplexGL n)}

/-- The Galois action on the characters `M → ℂˣ`; it is the representation of `centreRep ρ`. -/
abbrev charRep {M : Type} [AddCommGroup M] (ρ : Representation ℤ Gal(AlgebraicClosure F/F) M) :
    Representation ℤ Gal(AlgebraicClosure F/F) (M →ₗ[ℤ] Additive ℂˣ) :=
  ρ.linHom (Representation.trivial ℤ Gal(AlgebraicClosure F/F) (Additive ℂˣ))

/-- The additive coordinates `z ↦ (m ↦ eval z m)` of a centre model. -/
def coord (C : CentreModel p B Z) : Additive Z ≃+ (C.M →ₗ[ℤ] Additive ℂˣ) :=
  AddEquiv.trans (MulEquiv.toAdditive C.eval)
    (AddMonoidHom.toMultiplicativeLeftAddEquiv.symm.trans (addMonoidHomLequivInt ℤ).toAddEquiv)

/-- `coord` evaluates through `CentreModel.eval`. -/
theorem coord_apply (C : CentreModel p B Z) (z : Z) (m : C.M) :
    coord C (Additive.ofMul z) m = Additive.ofMul (C.eval z (ofAdd m)) :=
  rfl

/-- Conjugation by a lift `b` of `B` is the Galois action of the image of `b` in coordinates. -/
theorem coord_action (C : CentreModel p B Z) {b : ComplexGL n × W} (hb : b ∈ B) (z : Z) :
    ∃ y : Z, y.val = b.1 * z.val * b.1⁻¹ ∧
      coord C (Additive.ofMul y) = charRep C.ρ (p b.2) (coord C (Additive.ofMul z)) := by
  obtain ⟨y, hy, hm⟩ := C.action b hb z
  refine ⟨y, hy, LinearMap.ext fun m => ?_⟩
  change Additive.ofMul (C.eval y (ofAdd m)) =
    Additive.ofMul (C.eval z (ofAdd (C.ρ (p b.2)⁻¹ m)))
  rw [← hm (C.ρ (p b.2)⁻¹ m), ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    Module.End.one_apply]

end Coordinates

section Transport

variable {F : Type} [Field F]

/-- The action on characters is constant on cosets of the kernel of the action. -/
theorem centreRep_eq_of_mem_ker {M : Type} [AddCommGroup M]
    (ρ : Representation ℤ Gal(AlgebraicClosure F/F) M) {σ τ : Gal(AlgebraicClosure F/F)}
    (h : σ⁻¹ * τ ∈ ρ.ker) : charRep ρ σ = charRep ρ τ := by
  have h1 : charRep ρ (σ⁻¹ * τ) = 1 := by
    refine LinearMap.ext fun f => ?_
    have h' : ρ (σ⁻¹ * τ)⁻¹ = 1 := ρ.ker.inv_mem h
    exact congrArg (fun k => f.comp k) h'
  have h2 : τ = σ * (σ⁻¹ * τ) := by group
  rw [h2, map_mul, h1, mul_one]

/-- A dense subgroup meets every coset of the intersection of two open subgroups. -/
theorem exists_mem_ker_of_dense {W : Type*} [Group W] [TopologicalSpace W]
    {p : W →* Gal(AlgebraicClosure F/F)} (hp : DenseRange p)
    {U V : Subgroup Gal(AlgebraicClosure F/F)} (hU : IsOpen (U : Set Gal(AlgebraicClosure F/F)))
    (hV : IsOpen (V : Set Gal(AlgebraicClosure F/F))) (σ : Gal(AlgebraicClosure F/F)) :
    ∃ w, σ⁻¹ * p w ∈ U ∧ σ⁻¹ * p w ∈ V := by
  have ho : IsOpen ((fun τ => σ⁻¹ * τ) ⁻¹' (U : Set Gal(AlgebraicClosure F/F)) ∩
      (fun τ => σ⁻¹ * τ) ⁻¹' (V : Set Gal(AlgebraicClosure F/F))) :=
    (hU.preimage (continuous_const.mul continuous_id)).inter (hV.preimage (continuous_const.mul continuous_id))
  obtain ⟨w, hw⟩ := hp.exists_mem_open ho
    ⟨σ, show σ⁻¹ * σ ∈ U ∧ σ⁻¹ * σ ∈ V by rw [inv_mul_cancel]; exact ⟨U.one_mem, V.one_mem⟩⟩
  exact ⟨w, hw⟩

variable {n : ℕ}

/-- Conjugation by `g` between two subgroups that it exchanges. -/
def conjEquiv {Z₁ Z₂ : Subgroup (ComplexGL n)} (g : ComplexGL n)
    (hZ : ∀ z ∈ Z₁, g * z * g⁻¹ ∈ Z₂) (hZ' : ∀ z ∈ Z₂, g⁻¹ * z * g ∈ Z₁) : Z₁ ≃* Z₂ where
  toFun z := ⟨g * z * g⁻¹, hZ z z.2⟩
  invFun z := ⟨g⁻¹ * z * g, hZ' z z.2⟩
  left_inv z := Subtype.ext (by simp [mul_assoc])
  right_inv z := Subtype.ext (by simp [mul_assoc])
  map_mul' x y := Subtype.ext (by simp [mul_assoc])

/-- `conjEquiv g` is conjugation by `g` on underlying matrices. -/
theorem conjEquiv_val {Z₁ Z₂ : Subgroup (ComplexGL n)} (g : ComplexGL n)
    (hZ : ∀ z ∈ Z₁, g * z * g⁻¹ ∈ Z₂) (hZ' : ∀ z ∈ Z₂, g⁻¹ * z * g ∈ Z₁) (z : Z₁) :
    (conjEquiv g hZ hZ' z).val = g * z.val * g⁻¹ :=
  rfl

variable {W : Type*} [Group W] {p : W →* Gal(AlgebraicClosure F/F)}
  {B₁ B₂ : Subgroup (ComplexGL n × W)} {Z₁ Z₂ : Subgroup (ComplexGL n)}

/-- The isomorphism of character modules induced by an isomorphism of centres. -/
def charEquiv (C₁ : CentreModel p B₁ Z₁) (C₂ : CentreModel p B₂ Z₂) (φ : Z₁ ≃* Z₂) :
    (C₁.M →ₗ[ℤ] Additive ℂˣ) ≃ₗ[ℤ] (C₂.M →ₗ[ℤ] Additive ℂˣ) :=
  (((coord C₁).symm.trans (MulEquiv.toAdditive φ)).trans (coord C₂)).toIntLinearEquiv

/-- `charEquiv` is `φ` in the coordinates `coord`. -/
theorem charEquiv_coord (C₁ : CentreModel p B₁ Z₁) (C₂ : CentreModel p B₂ Z₂) (φ : Z₁ ≃* Z₂)
    (z : Z₁) : charEquiv C₁ C₂ φ (coord C₁ (Additive.ofMul z)) = coord C₂ (Additive.ofMul (φ z)) := by
  change coord C₂ (MulEquiv.toAdditive φ ((coord C₁).symm (coord C₁ (Additive.ofMul z)))) = _
  rw [AddEquiv.symm_apply_apply]
  rfl

/-- Conjugation by an element carrying the first centre and the first group of lifts onto the
second ones is Galois-equivariant in character coordinates. -/
theorem charEquiv_comm [TopologicalSpace W] (hp : DenseRange p) (C₁ : CentreModel p B₁ Z₁)
    (C₂ : CentreModel p B₂ Z₂) (g : ComplexGL n) (hZ : ∀ z ∈ Z₁, g * z * g⁻¹ ∈ Z₂)
    (hZ' : ∀ z ∈ Z₂, g⁻¹ * z * g ∈ Z₁) (hB : ∀ w, ∃ b ∈ B₁, b.2 = w)
    (hBB : ∀ b ∈ B₁, (g * b.1 * g⁻¹, b.2) ∈ B₂) (σ : Gal(AlgebraicClosure F/F)) :
    (charEquiv C₁ C₂ (conjEquiv g hZ hZ')).toLinearMap ∘ₗ charRep C₁.ρ σ =
      charRep C₂.ρ σ ∘ₗ (charEquiv C₁ C₂ (conjEquiv g hZ hZ')).toLinearMap := by
  obtain ⟨w, h₁, h₂⟩ := exists_mem_ker_of_dense hp C₁.smooth C₂.smooth σ
  rw [centreRep_eq_of_mem_ker C₁.ρ h₁, centreRep_eq_of_mem_ker C₂.ρ h₂]
  obtain ⟨b, hb, rfl⟩ := hB w
  refine LinearMap.ext fun f => ?_
  obtain ⟨z, rfl⟩ : ∃ z : Z₁, coord C₁ (Additive.ofMul z) = f :=
    ⟨Additive.toMul ((coord C₁).symm f), (coord C₁).apply_symm_apply f⟩
  obtain ⟨y, hy, hcy⟩ := coord_action C₁ hb z
  obtain ⟨y', hy', hcy'⟩ := coord_action C₂ (hBB b hb) (conjEquiv g hZ hZ' z)
  have hyy : conjEquiv g hZ hZ' y = y' := Subtype.ext (by
    rw [hy', conjEquiv_val, conjEquiv_val, hy]
    group)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← hcy, charEquiv_coord, charEquiv_coord, ← hcy', hyy]

/-- Two centre models exchanged by conjugation by `g` have localization kernels of the same
order. -/
theorem kernelOrder_eq [NumberField F] [TopologicalSpace W] (hp : DenseRange p)
    (C₁ : CentreModel p B₁ Z₁) (C₂ : CentreModel p B₂ Z₂) (g : ComplexGL n)
    (hZ : ∀ z ∈ Z₁, g * z * g⁻¹ ∈ Z₂) (hZ' : ∀ z ∈ Z₂, g⁻¹ * z * g ∈ Z₁)
    (hB : ∀ w, ∃ b ∈ B₁, b.2 = w) (hBB : ∀ b ∈ B₁, (g * b.1 * g⁻¹, b.2) ∈ B₂) :
    C₁.kernelOrder = C₂.kernelOrder := by
  have := centreRep_smooth C₁.ρ C₁.smooth
  have := centreRep_smooth C₂.ρ C₂.smooth
  have e : centreRep C₁.ρ ≅ centreRep C₂.ρ :=
    Rep.mkIso (Representation.Equiv.mk (ρ := charRep C₁.ρ) (σ := charRep C₂.ρ)
      (charEquiv C₁ C₂ (conjEquiv g hZ hZ')) (charEquiv_comm hp C₁ C₂ g hZ hZ' hB hBB))
  exact card_absoluteSha_eq e

end Transport

section Conjugation

/-- Conjugation by `g` maps `P` onto `Q` when it maps `P` into `Q` and its inverse maps `Q`
into `P`. -/
theorem map_conj_eq {G : Type*} [Group G] (g : G) {P Q : Subgroup G}
    (h₁ : ∀ x ∈ P, g * x * g⁻¹ ∈ Q) (h₂ : ∀ x ∈ Q, g⁻¹ * x * g⁻¹⁻¹ ∈ P) :
    P.map (MulAut.conj g).toMonoidHom = Q := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact h₁ y hy
  · intro hx
    refine ⟨g⁻¹ * x * g⁻¹⁻¹, h₂ x hx, ?_⟩
    change g * (g⁻¹ * x * g⁻¹⁻¹) * g⁻¹ = x
    group

/-- Conjugation by `g` preserves relative indices of subgroups exchanged by it. -/
theorem relIndex_eq_of_conj {G : Type*} [Group G] (g : G) {P Q P' Q' : Subgroup G}
    (h₁ : ∀ x ∈ P, g * x * g⁻¹ ∈ P') (h₂ : ∀ x ∈ P', g⁻¹ * x * g⁻¹⁻¹ ∈ P)
    (k₁ : ∀ x ∈ Q, g * x * g⁻¹ ∈ Q') (k₂ : ∀ x ∈ Q', g⁻¹ * x * g⁻¹⁻¹ ∈ Q) :
    P.relIndex Q = P'.relIndex Q' := by
  rw [← map_conj_eq g h₁ h₂, ← map_conj_eq g k₁ k₂]
  exact (Subgroup.relIndex_map_map_of_injective P Q (MulAut.conj g).injective).symm

variable {W : Type*} [Group W]

/-- An element of the dual group commutes with the fixed dual centre. -/
theorem conj_fixedG {L : TwistedMatrixLGroup W} {g z : ComplexGL L.n} (hg : g ∈ L.dual)
    (hz : z ∈ fixedG L) : g * z * g⁻¹ = z := by
  have hc := Subgroup.mem_centralizer_iff.mp (Subgroup.mem_comap.mp hz.2) _ hg
  have hc' : g * z = z * g := by simpa using congrArg Prod.fst hc
  rw [hc', mul_inv_cancel_right]

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {D E : S.Datum}
  {g : ComplexGL S.L.untwisted.n}

/-- An equivalence of global data conjugates the first dual centre into the second. -/
theorem conj_mem_centreH (h : D.IsEquivalence E g) {z : ComplexGL S.L.untwisted.n}
    (hz : z ∈ centreH D.datum) : g * z * g⁻¹ ∈ centreH E.datum := by
  refine ⟨Setting.conj_mem_dual_of_isEquivalence h hz.1,
    Subgroup.mem_centralizer_iff.mpr fun y hy => ?_⟩
  have hy' := Setting.conj_mem_dual_of_isEquivalence h.symm hy
  have hc := Subgroup.mem_centralizer_iff.mp hz.2 _ hy'
  rw [inv_inv] at hc
  calc y * (g * z * g⁻¹) = g * ((g⁻¹ * y * g) * z) * g⁻¹ := by group
    _ = g * (z * (g⁻¹ * y * g)) * g⁻¹ := by rw [hc]
    _ = g * z * g⁻¹ * y := by group

/-- An equivalence of global data conjugates the first fixed centre into the second. -/
theorem conj_mem_fixedH (h : D.IsEquivalence E g) {z : ComplexGL S.L.untwisted.n}
    (hz : z ∈ fixedH D.datum) : g * z * g⁻¹ ∈ fixedH E.datum := by
  refine ⟨Setting.conj_mem_dual_of_isEquivalence h hz.1,
    Subgroup.mem_comap.mpr (Subgroup.mem_centralizer_iff.mpr fun y hy => ?_)⟩
  have hy' := Setting.mem_group_of_isEquivalence h.symm hy
  have hc := Subgroup.mem_centralizer_iff.mp (Subgroup.mem_comap.mp hz.2) _ hy'
  rw [map_inv, inv_inv] at hc
  rw [map_mul, map_mul, map_inv]
  calc y * (MonoidHom.inl _ S.W g * MonoidHom.inl _ S.W z * (MonoidHom.inl _ S.W g)⁻¹) =
      MonoidHom.inl _ S.W g * ((MonoidHom.inl _ S.W g)⁻¹ * y * MonoidHom.inl _ S.W g *
        MonoidHom.inl _ S.W z) * (MonoidHom.inl _ S.W g)⁻¹ := by group
    _ = MonoidHom.inl _ S.W g * (MonoidHom.inl _ S.W z *
        ((MonoidHom.inl _ S.W g)⁻¹ * y * MonoidHom.inl _ S.W g)) * (MonoidHom.inl _ S.W g)⁻¹ := by
      rw [hc]
    _ = MonoidHom.inl _ S.W g * MonoidHom.inl _ S.W z * (MonoidHom.inl _ S.W g)⁻¹ * y := by group

/-- An equivalence of global data conjugates the first automorphism group into the
second. -/
theorem conj_mem_aut (h : D.IsEquivalence E g) {z : ComplexGL S.L.untwisted.n}
    (hz : z ∈ D.datum.aut) : g * z * g⁻¹ ∈ E.datum.aut := by
  have h' := (h.symm.trans hz).trans h
  rwa [← mul_assoc] at h'

/-- An equivalence of global data conjugates the inner automorphisms of the first datum into
those of the second. -/
theorem conj_mem_outKernel (h : D.IsEquivalence E g) {z : ComplexGL S.L.untwisted.n}
    (hz : z ∈ D.datum.outKernel) : g * z * g⁻¹ ∈ E.datum.outKernel := by
  obtain ⟨hza, k, hk, hkz⟩ := hz
  refine ⟨conj_mem_aut h hza, g * k * g⁻¹, Setting.conj_mem_dual_of_isEquivalence h hk,
    fun y hy => ?_⟩
  have key := hkz _ (Setting.conj_mem_dual_of_isEquivalence h.symm hy)
  rw [inv_inv] at key
  calc g * z * g⁻¹ * y * (g * z * g⁻¹)⁻¹ = g * (z * (g⁻¹ * y * g) * z⁻¹) * g⁻¹ := by group
    _ = g * (k * (g⁻¹ * y * g) * k⁻¹) * g⁻¹ := by rw [key]
    _ = g * k * g⁻¹ * y * (g * k * g⁻¹)⁻¹ := by group

/-- Equivalent global data have barred centres of the same order. -/
theorem barredCentreOrder_eq (h : D.IsEquivalence E g) :
    barredCentreOrder D.datum = barredCentreOrder E.datum :=
  relIndex_eq_of_conj g
    (fun z hz => by rw [conj_fixedG h.1 hz]; exact hz)
    (fun z hz => by rw [conj_fixedG (S.L.untwisted.dual.inv_mem h.1) hz]; exact hz)
    (fun z hz => conj_mem_fixedH h hz) (fun z hz => conj_mem_fixedH h.symm hz)

/-- Equivalent global data have outer automorphism groups of the same order. -/
theorem card_out_eq (h : D.IsEquivalence E g) : Nat.card D.datum.Out = Nat.card E.datum.Out :=
  relIndex_eq_of_conj (P := D.datum.outKernel) (Q := D.datum.aut) g
    (fun _ hz => conj_mem_outKernel h hz) (fun _ hz => conj_mem_outKernel h.symm hz)
    (fun _ hz => conj_mem_aut h hz) (fun _ hz => conj_mem_aut h.symm hz)

/-- Equivalent realized global data have the same ratio `k` of localization kernels. -/
theorem k_eq {D E : S.Datum} (RD : Realization D) (RE : Realization E)
    (hD : D.datum.IsElliptic) (hE : E.datum.IsElliptic)
    (cG cG' : CentreCoordinates S.twist.star.reductive S.dualModel)
    (cH : CentreCoordinates RD.group.reductive RD.dualModel)
    (cH' : CentreCoordinates RE.group.reductive RE.dualModel) (h : D.IsEquivalence E g) :
    k (RD.globalData hD cG cH) = k (RE.globalData hE cG' cH') := by
  have hH : (RD.globalData hD cG cH).H.kernelOrder = (RE.globalData hE cG' cH').H.kernelOrder := by
    obtain ⟨c, -, hc⟩ := D.datum.split
    refine kernelOrder_eq (p := S.projection.toMonoidHom) S.dense _ _ g
      (fun z hz => conj_mem_centreH h hz)
      (fun z hz => by simpa only [inv_inv] using conj_mem_centreH h.symm hz)
      (fun w => ⟨c w, (hc w).1, (hc w).2⟩) (fun b hb => ?_)
    have hm := Setting.mem_group_of_isEquivalence h hb
    convert hm using 1
    ext <;> simp
  change ((RD.globalData hD cG cH).H.kernelOrder : ℚ) / (RD.globalData hD cG cH).G.kernelOrder =
    ((RE.globalData hE cG' cH').H.kernelOrder : ℚ) / (RE.globalData hE cG' cH').G.kernelOrder
  rw [hH]
  rfl

end Conjugation

end CoefficientProof

open CoefficientProof

/-- The coefficient `ι(G,G')` of a realized representative depends only on its class in
`E_ell(G)`. -/
theorem Setting.coefficientIndependence {F : Type} [Field F] [NumberField F] (S : Setting F) :
    S.CoefficientIndependenceStatement := by
  intro c x y
  obtain ⟨g, hg⟩ : x.datum.Equivalent y.datum :=
    Quotient.exact (x.class_eq.trans y.class_eq.symm)
  change arthurCoefficient (x.realization.globalData x.property.2 x.centreG x.centreH) =
    arthurCoefficient (y.realization.globalData y.property.2 y.centreG y.centreH)
  simp only [arthurCoefficient]
  rw [k_eq x.realization y.realization x.property.2 y.property.2 x.centreG y.centreG x.centreH
    y.centreH hg, barredCentreOrder_eq hg, card_out_eq hg]

end Langlands.Endoscopy.Global
