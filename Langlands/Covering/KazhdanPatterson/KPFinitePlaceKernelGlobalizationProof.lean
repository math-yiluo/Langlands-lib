import Langlands.Covering.KazhdanPatterson.KPFinitePlaceKernelGlobalizationStatement
import Langlands.Covering.KazhdanPatterson.KPMilnorKernelProof

/-! # Proof of the globalization of a kernel homomorphism at a finite place -/

noncomputable section

namespace Langlands.KazhdanPatterson

open IsDedekindDomain NumberField KTheory Covering.BrylinskiDeligne

universe u v

section KernelHom

variable {F : Type u} [Field F] {r : ℕ}

/-- In rank at least two, every torus defect of the type A Steinberg group is the defect
`TypeAKernel.d` at the first simple root. -/
theorem typeASteinbergDefect_val_eq_d (α : TypeARoot (r + 1 + 1 + 1)) (a b : Fˣ) :
    (typeASteinbergDefect α a b : TypeASteinbergGroup (r + 1 + 1) F) = TypeAKernel.d F r a b := by
  obtain ⟨⟨i, j⟩, hij⟩ := α
  change SteinbergGroup.torusDefect (typeASteinbergData (r + 2)) ⟨(i, j), hij⟩ a b = _
  rw [SteinbergGroup.torusDefect, ← TypeAFamily.defect_of_ne hij, TypeAKernel.defect_eq_d hij]

/-- Over an infinite field and in rank at least two, every Steinberg symbol `S` is the defect
law of a homomorphism on the kernel of the type A Steinberg projection: some homomorphism sends
every torus defect `d_α(a, b)` to `S a b`. -/
theorem exists_typeASteinbergKernelHom [Infinite F] {A : Type v} [CommGroup A]
    (S : SteinbergSymbol F A) :
    ∃ θ : (typeASteinbergProjection (r + 1 + 1) F).ker →* A,
      ∀ (α : TypeARoot (r + 1 + 1 + 1)) (a b : Fˣ), θ (typeASteinbergDefect α a b) = S a b := by
  obtain ⟨-, e, he⟩ := kpMilnorKernel F r
  refine ⟨(MilnorK2.lift S).comp e.symm.toMonoidHom, fun α a b => ?_⟩
  have h : typeASteinbergDefect α a b = e (MilnorK2.symbol F a b) := by
    apply Subtype.ext
    rw [he (TypeARoot.simple 0) ⟨0, rfl⟩ a b]
    exact (typeASteinbergDefect_val_eq_d α a b).trans
      (typeASteinbergDefect_val_eq_d (TypeARoot.simple 0) a b).symm
  rw [h, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
    MilnorK2.lift_symbol]

end KernelHom

/-- **Globalization of a kernel homomorphism at a finite place.** At every place the Hilbert
symbol supplies a kernel homomorphism with the prescribed torus defects (Matsumoto's theorem,
`kpMilnorKernel`); at the finite place `v` that member is replaced by `ψ`, carried back to the
roots of unity of `K`. -/
theorem kpFinitePlaceKernelGlobalization : KPFinitePlaceKernelGlobalizationStatement.{u} := by
  intro K _ _ n _ hζ v r ψ hψ
  classical
  have hloc (w : KTheory.NumberFieldPlace K) :
      ∃ θ : (typeASteinbergProjection (r + 1 + 1) (placeCompletion K w)).ker →* rootsOfUnity n K,
        ∀ (α : TypeARoot (r + 1 + 1 + 1)) (a b : (placeCompletion K w)ˣ),
          θ (typeASteinbergDefect α a b) =
            (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹ := by
    have : CharZero (placeCompletion K w) :=
      charZero_of_injective_algebraMap (algebraMap K (placeCompletion K w)).injective
    obtain ⟨θ, hθ⟩ := exists_typeASteinbergKernelHom (r := r) (placeSteinbergSymbol hζ w)
    refine ⟨θ, fun α a b => ?_⟩
    rw [hθ, WeilHilbertSymbol.kpNumberFieldPlacePairing, MonoidHom.inv_apply,
      MonoidHom.inv_apply, inv_inv, SteinbergSymbol.toPairing_apply]
  choose ρ₀ hρ₀ using hloc
  let ρv : (typeASteinbergProjection (r + 1 + 1) (placeCompletion K (.inl v))).ker →*
      rootsOfUnity n K :=
    (kpFinitePlaceCoefficientEquiv hζ v).symm.toMonoidHom.comp ψ
  refine ⟨Function.update ρ₀ (.inl v) ρv, fun w α a b => ?_, ?_⟩
  · by_cases hw : w = .inl v
    · subst hw
      rw [Function.update_self]
      revert a b
      change ∀ a b : (HeightOneSpectrum.adicAbv K v).Completionˣ,
        (kpFinitePlaceCoefficientEquiv hζ v).symm (ψ (typeASteinbergDefect α a b)) =
          (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ (.inl v) a b)⁻¹
      intro a b
      rw [hψ, MonoidHom.inv_apply, MonoidHom.inv_apply,
        WeilHilbertSymbol.kpNumberFieldPlacePairing_finite,
        ← map_inv (kpFinitePlaceCoefficientEquiv hζ v), MulEquiv.symm_apply_apply]
    · rw [Function.update_of_ne hw]
      exact hρ₀ w α a b
  · refine MonoidHom.ext fun z => ?_
    change kpFinitePlaceCoefficientEquiv hζ v (Function.update ρ₀ (.inl v) ρv (.inl v) z) = ψ z
    rw [Function.update_self]
    exact MulEquiv.apply_symm_apply _ _

end Langlands.KazhdanPatterson
