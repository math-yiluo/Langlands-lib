import Langlands.Correspondence.Laumon.CanonicalExtensionFunctor
import Langlands.Correspondence.Laumon.EndLisseSlopes
import Langlands.Correspondence.Laumon.FourierZeroExtensionReductionProof
import Langlands.Correspondence.Laumon.LocalFourierExchangedCompositionReduction
import Langlands.Correspondence.Laumon.LocalFourierLisseLiftInputs
import Langlands.Correspondence.Laumon.LocalFourierOriginPhaseLift
import Langlands.Correspondence.Laumon.ZeroExtensionPerverseProof
import Langlands.Correspondence.Laumon.ZeroExtensionPullbackProof

/-!
# Reduction of the exchanged double transform to the first transform at the origin

`LocalFourierExchangedDoubleTransformStatement` (the exchanged analogue of Laumon (1987),
(2.5.6), printed p. 169) asks for a section `Can` of the restriction to `η_∞'` such that
`W ↦ 𝓗⁻¹(𝓕ψ(𝓕ψ(j_!Can(W)[1])))|η_∞'` lifts `F^(0,∞')` on the inputs `G(W)`, for every lift `G`
of `F^(∞',0)` on the inputs with slopes `< 1`; the restriction is to the punctured trait at
infinity of the line `fourierLine k`, as the end `.dualInfinity`. Write `M_F = 𝓕ψ(j_!F[1])` for
a lisse sheaf `F` on `𝔾_m = A - {0}` (`gmFourierZeroExtendedShift`). The argument uses three
properties of the first transform `M_F`:

* `FourierZeroExtendedShiftOriginCyclesStatement`, stated here (Laumon (2.3.2), Proposition
  (2.3.2.1) (iii), printed pp. 159–160, and Lemme (2.4.2.1) (ii), printed p. 162): there are a
  lift `Y` of `F^(∞',0)` on the inputs `F|η_∞'` and a natural map `q : M_F|_{T₀}[-1] ⟶ j₀! Y(F)`
  whose cone is pulled back from `Spec k`. So `Y(F)` is the vanishing cycles of `M_F` at the
  origin in degree `0` of `M_F|_{T₀}[-1]`.
* Lissity, from the published `FourierZeroExtensionRanksStatement` (module `FourierRanks`,
  Corollaire (2.3.1.3) (i), printed p. 159): if all slopes of `F|η_∞'` are `< 1`, every
  cohomology sheaf of `M_F` is lisse on `𝔾_m` (`isAdicLisseSheaf_gmFourierZeroExtendedShift`).
* `FourierZeroExtendedShiftTameStatement`, stated here ((2.5.5), printed pp. 168–169, from
  (2.3.3.1) (iii), (2.4.2.1) (ii) and (iii), (2.5.3) and (2.5.4)): if moreover `F` is tame at the
  origin, `𝓗⁻¹(M_F)|η_∞` is tame.

`LocalFourierExchangedDoubleTransformReduction` states that these three properties and
`LocalFourierOriginPhaseLiftStatement` (the second transform at `∞'` as a lift of `F^(0,∞')` on
the vanishing cycles at the origin) imply `LocalFourierExchangedDoubleTransformStatement`;
`localFourierExchangedDoubleTransformReduction` proves it.

The proof takes `Can` from `exists_canonicalExtensionFunctor` at `∞'`: a section of the
restriction to `η_∞'` with values tame at the origin. For `W` with slopes `< 1`, `Can(W)|η_∞' ≅ W`
has slopes `< 1` (`endSlopeDim_of_equiv`), and `M_{Can(W)}` is perverse
(`isCurvePerverse_fourier_zeroExtendedShift` with `zeroExtensionPerverse`). On the inputs
`Can(W)|η_∞' ≅ W`, the lift `Y ∘ Can` is a lift of `F^(∞',0)` (`IsLocalFourierLisseLift.comp`
and `IsLocalFourierLisseLift.ofInputIso`), hence isomorphic to `G`
(`nonempty_iso_of_isLocalFourierLisseLift`). `LocalFourierOriginPhaseLiftStatement`, applied to
`K = M_{Can(-)}`, `V = Y ∘ Can` and `q` restricted along `Can`, makes the double transform a lift
of `F^(0,∞')` on the inputs `Y ∘ Can`, and `IsLocalFourierLisseLift.ofInputIso` transports it to
the inputs `G`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

namespace Langlands.Henniart.Laumon

section Functor

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ))

/-- `F ↦ 𝓕ψ(j_!F[1])`: the Fourier transform of the shifted extension by zero to the affine line
of a lisse sheaf on `𝔾_m`. Its value at `F` is the transform of `zeroExtendedShift k ℓ F`. -/
abbrev gmFourierZeroExtendedShift :
    LisseSheaf ℓ (gmOpen k) ⥤ Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧ :=
  (zeroExtensionFunctor k ℓ (fourierLine k) (gmOpen k) ⋙ shiftFunctor _ (1 : ℤ)) ⋙
    boundedConstructibleArithmeticFourier k ℓ ψ

end Functor

section Statements

/-- **The vanishing cycles at the origin of the first transform** (Laumon (1987), (2.3.2) and
Proposition (2.3.2.1) (iii), printed pp. 159–160, and Lemme (2.4.2.1) (ii), printed p. 162, as
used in (2.5.6), printed p. 169, with the two lines exchanged). For a nontrivial `ψ` and every
compatible system `S`, there are a functor `Y` from lisse sheaves on `𝔾_m` to lisse sheaves on
the punctured trait `η₀` and a natural map `q : 𝓕ψ(j_!F[1])|_{T₀}[-1] ⟶ j₀! Y(F)` such that `Y`
lifts the local Fourier transform `F^(∞',0)` (the phase `.infinityZero`) on the inputs `F|η_∞'`,
and the cone of every `q F` is pulled back along `b : T₀ ⟶ Spec k`: there is a distinguished
triangle `Lb^* P ⟶ 𝓕ψ(j_!F[1])|_{T₀}[-1] ⟶ j₀! Y(F) ⟶ Lb^* P[1]` with second arrow `q F`. -/
def FourierZeroExtendedShiftOriginCyclesStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 → ∀ S : LocalFourierSystem k,
    ∃ (Y : LisseSheaf ℓ (gmOpen k) ⥤ LocalFourierEndLisse k ℓ .zero)
      (q : gmFourierZeroExtendedShift k ℓ ψ ⋙ originTraitShiftedRestriction k ℓ ⟶
        Y ⋙ originZeroExtensionInput k ℓ),
      IsLocalFourierLisseLift ℓ ψ .infinityZero S (gmEndRestriction k ℓ .dualInfinity) Y ∧
      ∀ F : LisseSheaf ℓ (gmOpen k),
        ∃ (P : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology (Spec (.of k))) Ab.{u + 1})
            (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (Spec (.of k)))))
          (a : L((endTraitBase k)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj P ⟶
            (originTraitShiftedRestriction k ℓ).obj ((gmFourierZeroExtendedShift k ℓ ψ).obj F))
          (c : (originZeroExtensionInput k ℓ).obj (Y.obj F) ⟶
            (L((endTraitBase k)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj P) ⟦(1 : ℤ)⟧),
          Triangle.mk a (q.app F) c ∈ distTriang _

/-- **Tameness of the first transform at infinity** (Laumon (1987), (2.5.5), printed
pp. 168–169, from Proposition (2.3.3.1) (iii), printed p. 161, Lemme (2.4.2.1) (ii) and (iii),
printed p. 162, (2.5.3) and (2.5.4), printed pp. 165–168). For a nontrivial `ψ` and a lisse
sheaf `F` on `𝔾_m`, tame at the origin, whose restriction to `η_∞'` has all slopes `< 1`, the
restriction `𝓗⁻¹(𝓕ψ(j_!F[1]))|η_∞` is tame. -/
def FourierZeroExtendedShiftTameStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 → ∀ F : LisseSheaf ℓ (gmOpen k),
    IsTameLisseAt k ℓ .dualZero F →
    endLisseSlopesLessThanOne k ℓ ((gmEndRestriction k ℓ .dualInfinity).obj F) →
    IsTameEndLisse k ℓ
      ((lineEndCohomologyFunctor k ℓ .infinity (-1)).obj ((gmFourierZeroExtendedShift k ℓ ψ).obj F))

/-- **Reduction of the exchanged double transform** (the exchanged analogue of Laumon (1987),
(2.5.6), printed p. 169). The second transform at `∞'` as a lift on the vanishing cycles at the
origin (`LocalFourierOriginPhaseLiftStatement`), the vanishing cycles of the first transform
`F ↦ 𝓕ψ(j_!F[1])` at the origin (`FourierZeroExtendedShiftOriginCyclesStatement`), Laumon's
Corollaire (2.3.1.3) for `j_!F[1]` (`FourierZeroExtensionRanksStatement`) and the tameness of the
first transform at infinity (`FourierZeroExtendedShiftTameStatement`) imply
`LocalFourierExchangedDoubleTransformStatement`. -/
def LocalFourierExchangedDoubleTransformReduction : Prop :=
  LocalFourierOriginPhaseLiftStatement.{u, u + 2, u + 1} →
    FourierZeroExtendedShiftOriginCyclesStatement.{u} →
    FourierZeroExtensionRanksStatement.{u} →
    FourierZeroExtendedShiftTameStatement.{u} →
    LocalFourierExchangedDoubleTransformStatement.{u}

end Statements

section Lissity

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- **Lissity of the first transform on `𝔾_m`** (Laumon (1987), Corollaire (2.3.1.3) (i),
printed p. 159, through `FourierZeroExtensionRanksStatement`). For `ψ ≠ 1` and a lisse sheaf `F`
on `𝔾_m` whose restriction to `η_∞'` has all slopes `< 1`, every cohomology sheaf of
`𝓕ψ(j_!F[1])` is lisse on `𝔾_m`. The punctured traits at `∞` and at `∞'` of the line are the same
scheme over it, so the slope hypothesis is that of `FourierZeroExtensionRanksStatement` on the
local monodromy of `𝓗⁻¹(j_!F[1])` at `∞` (`nonempty_infinityMonodromy_iso`); its conclusion for
`𝓕ψ(j_!F[1])[-1]` in degree `n + 1` gives degree `n`. -/
theorem isAdicLisseSheaf_gmFourierZeroExtendedShift (hR : FourierZeroExtensionRanksStatement.{u})
    (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) (F : LisseSheaf ℓ (gmOpen k))
    (hF : endLisseSlopesLessThanOne k ℓ ((gmEndRestriction k ℓ .dualInfinity).obj F)) (n : ℤ) :
    IsAdicLisseSheaf (((gmOpen k).ι)^*ᵃ[ℓ].obj
      (curveCohomologySheaf ℓ (fourierLine k).left
        ((gmFourierZeroExtendedShift k ℓ ψ).obj F) n)) := by
  have hV : ∀ μ : ℝ, 1 ≤ μ → slopeSummand (MonoidHom.id _)
      (infinityMonodromy k ℓ (zeroExtendedShift k ℓ F) (-1)) μ = ⊥ := fun μ hμ => by
    obtain ⟨e⟩ := nonempty_infinityMonodromy_iso k ℓ zeroExtensionPullback F
    rw [slopeSummand_eq_bot_iff_of_iso k ℓ e μ, ← Submodule.finrank_eq_zero]
    exact (endLisseSlopesLessThanOne_iff _).1 hF μ hμ
  obtain ⟨⟨hlisse, -⟩, -⟩ := (hR k ℓ ψ hψ F).1 hV
  exact (hlisse (n + 1)).of_iso (((gmOpen k).ι)^*ᵃ[ℓ].mapIso
    (curveCohomologySheafShiftIso ℓ (fourierLine k).left
      ((gmFourierZeroExtendedShift k ℓ ψ).obj F) (-1) (n + 1) n (by omega)))

end Lissity

/-- **Proof of the reduction.** `Can` is the canonical extension functor at `∞'`
(`exists_canonicalExtensionFunctor`). For `W` with slopes `< 1`, `Can(W)|η_∞' ≅ W` has slopes
`< 1`; so `isAdicLisseSheaf_gmFourierZeroExtendedShift` and the tameness statement apply to
`Can(W)`, and
`isCurvePerverse_fourier_zeroExtendedShift` shows that `𝓕ψ(j_!Can(W)[1])` is perverse. The lift
`Y` of the origin-cycles statement, restricted along `Can`, is a lift of `F^(∞',0)` on the inputs
`Can(W)|η_∞' ≅ W`, hence isomorphic to `G`. `LocalFourierOriginPhaseLiftStatement` with the
restricted `q` gives a lift on the inputs `Y ∘ Can`, transported to `G` along that
isomorphism. -/
theorem localFourierExchangedDoubleTransformReduction :
    LocalFourierExchangedDoubleTransformReduction.{u} := by
  intro hB hA hR hT k _ _ ℓ _ _ ψ hψ S
  obtain ⟨Can, ⟨e⟩, hCan⟩ := exists_canonicalExtensionFunctor k ℓ .dualInfinity
  refine ⟨Can, ⟨e⟩, fun G hG => ?_⟩
  obtain ⟨Y, q, hY, hq⟩ := hA k ℓ ψ hψ S
  have hslope : ∀ W : LocalFourierSlopeLisse k ℓ, endLisseSlopesLessThanOne k ℓ
      ((gmEndRestriction k ℓ .dualInfinity).obj (Can.obj W.obj)) := fun W =>
    (endLisseSlopesLessThanOne_iff _).2 fun μ hμ =>
      (endSlopeDim_of_equiv (fieldMonodromyEquivOfIso ℓ (e.app W.obj)) μ).trans
        ((endLisseSlopesLessThanOne_iff _).1 W.property μ hμ)
  let α : (ObjectProperty.ι (endLisseSlopesLessThanOne k ℓ) ⋙ Can) ⋙
      gmEndRestriction k ℓ .dualInfinity ≅ ObjectProperty.ι (endLisseSlopesLessThanOne k ℓ) :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e ≪≫ Functor.rightUnitor _
  obtain ⟨β⟩ := nonempty_iso_of_isLocalFourierLisseLift ℓ ψ .infinityZero S
    ((hY.comp (ObjectProperty.ι (endLisseSlopesLessThanOne k ℓ) ⋙ Can)).ofInputIso α) hG
  have hlift := hB k ℓ ψ hψ S (LocalFourierSlopeLisse k ℓ)
    ((ObjectProperty.ι (endLisseSlopesLessThanOne k ℓ) ⋙ Can) ⋙ gmFourierZeroExtendedShift k ℓ ψ)
    ((ObjectProperty.ι (endLisseSlopesLessThanOne k ℓ) ⋙ Can) ⋙ Y)
    (Functor.whiskerLeft (ObjectProperty.ι (endLisseSlopesLessThanOne k ℓ) ⋙ Can) q)
    (fun W => isCurvePerverse_fourier_zeroExtendedShift k ℓ zeroExtensionPerverse ψ hψ
      (Can.obj W.obj))
    (fun W n =>
      isAdicLisseSheaf_gmFourierZeroExtendedShift k ℓ hR ψ hψ (Can.obj W.obj) (hslope W) n)
    (fun W => hT k ℓ ψ hψ (Can.obj W.obj) (hCan W.obj) (hslope W))
    (fun W => hq (Can.obj W.obj))
  exact hlift.ofInputIso β

end Langlands.Henniart.Laumon
