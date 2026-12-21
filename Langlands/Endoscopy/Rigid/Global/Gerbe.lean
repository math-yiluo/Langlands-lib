import Langlands.Endoscopy.Rigid.Global.Cohomology
import Langlands.GroupTheory.CocycleMap

/-! # Realizing continuous classes of the rigid band by profinite extensions

Kaletha, *Global rigid inner forms*, §§3.5–3.6. The band has the inverse
limit topology, so continuous cochains need only be locally constant after
projection to each finite level.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField Galois NormalizedTwoCocycle

universe u

variable {F : Type u} [Field F] [NumberField F]
  (ι : PlaceEmbeddings F (AlgebraicClosure F))

/-- A continuous normalized two-cocycle for the global band. -/
abbrev BandCocycle :=
  {c : NormalizedTwoCocycle Gal(AlgebraicClosure F/F) (P ι (AlgebraicClosure F)) // Continuous c}

/-- The continuous cohomology relation in degree two. -/
def bandCocycleSetoid : Setoid (BandCocycle ι) where
  r c d := ∃ b : Gal(AlgebraicClosure F/F) → P ι (AlgebraicClosure F), Continuous b ∧
    ∀ σ τ, c.val (σ, τ) * b (σ * τ) = b σ * (σ • b τ) * d.val (σ, τ)
  iseqv := by
    refine ⟨fun c => ⟨fun _ => 1, continuous_const, fun σ τ => ?_⟩, ?_, ?_⟩
    · rw [smul_one, one_mul, one_mul, mul_one]
    · rintro c d ⟨b, hb, h⟩
      refine ⟨fun σ => (b σ)⁻¹, hb.inv, fun σ τ => ?_⟩
      change d.val (σ, τ) * (b (σ * τ))⁻¹ = (b σ)⁻¹ * (σ • (b τ)⁻¹) * c.val (σ, τ)
      apply mul_right_cancel (b := b (σ * τ))
      rw [smul_inv', ← mul_inv, inv_mul_cancel_right, mul_assoc, h, inv_mul_cancel_left]
    · rintro c d e ⟨b, hb, h⟩ ⟨a, ha, k⟩
      refine ⟨fun σ => b σ * a σ, hb.mul ha, fun σ τ => ?_⟩
      change c.val (σ, τ) * (b (σ * τ) * a (σ * τ)) =
        b σ * a σ * (σ • (b τ * a τ)) * e.val (σ, τ)
      rw [← mul_assoc, h, mul_assoc (b σ * _), k, smul_mul']
      ac_rfl

/-- Continuous `H²(Γ,P(F̄))` as a quotient of normalized cocycles. -/
abbrev BandH2 := Quotient (bandCocycleSetoid ι)

variable {ι}

namespace BandCocycle

/-- The class represented by the continuous factor set. -/
def toClass (c : BandCocycle ι) : BandH2 ι := Quotient.mk _ c

/-- The profinite group with multiplication twisted by `c`. -/
def extension (c : BandCocycle ι) : PExtension ι where
  carrier := c.val.Extension
  isTopologicalGroup := Extension.topologicalGroup c.val c.property
  compactSpace := (Extension.homeomorphProd c.val).symm.compactSpace
  t2Space := (Extension.homeomorphProd c.val).symm.t2Space
  totallyDisconnectedSpace := (Extension.homeomorphProd c.val).symm.totallyDisconnectedSpace
  incl := ⟨Extension.inl c.val, Extension.continuous_inl c.val⟩
  injective_incl := Extension.inl_injective c.val
  proj := ⟨Extension.projection c.val, Extension.continuous_projection c.val⟩
  surjective_proj := Extension.projection_surjective c.val
  range_incl := Extension.range_inl_eq_ker_projection c.val
  conj_incl := Extension.conjugate_inl c.val

/-- The normalized continuous section of the cocycle extension. -/
def sectionMap (c : BandCocycle ι) : Gal(AlgebraicClosure F/F) → c.extension.carrier :=
  Extension.sectionMap c.val

theorem continuous_sectionMap (c : BandCocycle ι) : Continuous c.sectionMap :=
  Extension.continuous_sectionMap c.val

theorem proj_sectionMap (c : BandCocycle ι) (σ : Gal(AlgebraicClosure F/F)) :
    c.extension.proj (c.sectionMap σ) = σ := rfl

theorem sectionMap_factorSet (c : BandCocycle ι) (σ τ : Gal(AlgebraicClosure F/F)) :
    c.sectionMap σ * c.sectionMap τ * (c.sectionMap (σ * τ))⁻¹ =
      c.extension.incl (c.val (σ, τ)) := Extension.sectionMap_factorSet c.val σ τ

end BandCocycle

/-- Being in the extension class `ξ`, witnessed by a continuous section. -/
def PExtension.Represents (E : PExtension ι) (ξ : BandH2 ι) : Prop :=
  ∃ (c : BandCocycle ι) (s : Gal(AlgebraicClosure F/F) → E.carrier),
    c.toClass = ξ ∧ Continuous s ∧ (∀ σ, E.proj (s σ) = σ) ∧
      ∀ σ τ, s σ * s τ * (s (σ * τ))⁻¹ = E.incl (c.val (σ, τ))

theorem BandCocycle.represents (c : BandCocycle ι) : c.extension.Represents c.toClass :=
  ⟨c, c.sectionMap, rfl, c.continuous_sectionMap, c.proj_sectionMap, c.sectionMap_factorSet⟩

/-- A choice of global extension for the given class. -/
def BandH2.extension (ξ : BandH2 ι) : PExtension ι := ξ.out.extension

theorem BandH2.represents (ξ : BandH2 ι) : ξ.extension.Represents ξ := by
  have h : ξ.out.toClass = ξ := Quotient.out_eq ξ
  exact (congrArg ξ.extension.Represents h).mp ξ.out.represents

/-- Two continuous lifts of the same function differ by a continuous band-valued map. -/
theorem PExtension.liftDifference (E : PExtension ι) {X : Type*} [TopologicalSpace X]
    {s t : X → E.carrier} (hs : Continuous s) (ht : Continuous t)
    (h : ∀ x, E.proj (s x) = E.proj (t x)) :
    ∃ b : X → P ι (AlgebraicClosure F), Continuous b ∧ ∀ x, s x = E.incl (b x) * t x := by
  have hm (x) : s x * (t x)⁻¹ ∈ E.incl.toMonoidHom.range := by
    rw [E.range_incl, MonoidHom.mem_ker]
    change E.proj (s x * (t x)⁻¹) = 1
    rw [map_mul, map_inv, h, mul_inv_cancel]
  choose b hb using (show ∀ x, ∃ p, E.incl p = s x * (t x)⁻¹ from hm)
  refine ⟨b, ?_, fun x => by rw [hb, inv_mul_cancel_right]⟩
  apply (E.incl.continuous.isClosedEmbedding E.injective_incl).isEmbedding.continuous_iff.mpr
  change Continuous (E.incl ∘ b)
  rw [show E.incl ∘ b = fun x => s x * (t x)⁻¹ from funext hb]
  exact hs.mul ht.inv

/-- The continuous section used to compute the class does not affect the result. -/
theorem PExtension.represents_unique {E : PExtension ι} {ξ η : BandH2 ι}
    (hξ : E.Represents ξ) (hη : E.Represents η) : ξ = η := by
  obtain ⟨c, s, rfl, hs, hs', hc⟩ := hξ
  obtain ⟨d, t, rfl, ht, ht', hd⟩ := hη
  obtain ⟨b, hb, hst⟩ := E.liftDifference hs ht fun σ => (hs' σ).trans (ht' σ).symm
  refine Quotient.sound ⟨b, hb, fun σ τ => ?_⟩
  have act : t σ * E.incl (b τ) = E.incl (σ • b τ) * t σ := by
    have h := E.conj_incl (t σ) (b τ)
    rw [ht'] at h
    rw [← h, inv_mul_cancel_right]
  apply E.injective_incl
  rw [map_mul, map_mul, map_mul, ← hc, ← hd]
  have he : (s (σ * τ))⁻¹ * E.incl (b (σ * τ)) = (t (σ * τ))⁻¹ := by
    rw [hst, mul_inv_rev, inv_mul_cancel_right]
  rw [mul_assoc (s σ * s τ), he, hst σ, hst τ, ← mul_assoc, mul_assoc (E.incl (b σ)),
    act]
  simp only [mul_assoc]

/-- Equality of classes gives an isomorphism over the Galois group and under the band. -/
theorem BandCocycle.exists_equiv {c d : BandCocycle ι} (h : c.toClass = d.toClass) :
    ∃ e : c.extension.carrier ≃ₜ* d.extension.carrier,
      (∀ p, e (c.extension.incl p) = d.extension.incl p) ∧
      ∀ x, d.extension.proj (e x) = c.extension.proj x := by
  obtain ⟨b, hb, hcd⟩ := Quotient.exact h
  let m : MapData c.val d.val (MonoidHom.id _) (MonoidHom.id _) :=
    ⟨b, fun _ _ => rfl, hcd⟩
  exact ⟨MapData.continuousEquivOfEquivs (ContinuousMulEquiv.refl _) (ContinuousMulEquiv.refl _)
    m hb, m.toMonoidHom_inl, fun _ => rfl⟩

end Langlands.Endoscopy.Rigid.Global
