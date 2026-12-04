import Langlands.Shimura.PEL.HarrisTaylorCMScaledDescent

/-! # Comparison of presheaves with scaled transporter maps -/

noncomputable section

universe uΛ uT uB vT vB

open CategoryTheory Opposite

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.Shimura.Coefficients Langlands.Global

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

section Descent

variable (p : Global.FinitePlace ℚ) (Λ : Type uΛ) [Field Λ]
  {B : Type uB} [Category.{vB} B] [Preadditive B] [Linear Λ B]
  (F₀ : (SmallCMLevel D)ᵒᵖ ⥤ B)

local notation "ℓ" => (harrisCoefficientPrime p : Λ)

/-- Pull back a presheaf to scaled levels with the map of each transporter multiplied by
the coefficient prime to the exponent difference. -/
def cmScaledPresheaf : (CMScaledLevel D ρ p)ᵒᵖ ⥤ B where
  obj U := F₀.obj (op U.unop.level)
  map {X Y} b := (ℓ ^ (X.unop.scale - Y.unop.scale)) •
    F₀.map (CMScaledLevel.Hom.hom b.unop).op
  map_id U := by
    change (ℓ ^ (U.unop.scale - U.unop.scale)) • F₀.map (𝟙 (op U.unop.level)) = _
    rw [Nat.sub_self, pow_zero, one_smul, F₀.map_id]
  map_comp {X Y Z} f g := by
    change (ℓ ^ (X.unop.scale - Z.unop.scale)) •
        F₀.map (CMScaledLevel.Hom.hom (f ≫ g).unop).op =
      ((ℓ ^ (X.unop.scale - Y.unop.scale)) • F₀.map (CMScaledLevel.Hom.hom f.unop).op) ≫
        ((ℓ ^ (Y.unop.scale - Z.unop.scale)) • F₀.map (CMScaledLevel.Hom.hom g.unop).op)
    have hXY : Y.unop.scale ≤ X.unop.scale := CMScaledLevel.Hom.le f.unop
    have hYZ : Z.unop.scale ≤ Y.unop.scale := CMScaledLevel.Hom.le g.unop
    have hscale : Y.unop.scale - Z.unop.scale + (X.unop.scale - Y.unop.scale) =
        X.unop.scale - Z.unop.scale := by omega
    simp only [unop_comp, CMScaledLevel.comp_hom, op_comp, F₀.map_comp, Linear.smul_comp,
      Linear.comp_smul, smul_smul, ← pow_add, hscale]

variable {T : Type uT} [Category.{vT} T] [Preadditive T] [Linear Λ T]
  (G : (CMScaledLevel D ρ p)ᵒᵖ ⥤ T) (O : SmallCMLevel D → T)
  (ψ : ∀ X : CMScaledLevel D ρ p, G.obj (op X) ≅ O X.level)
  (Q : T ⥤ B) [Q.Linear Λ]
  (η : G ⋙ Q ≅ cmScaledPresheaf D ρ p Λ F₀)

/-- The comparison at a scaled level after identifying its cohomology object with
that of the underlying level. -/
def cmScaledComparisonAt (X : CMScaledLevel D ρ p) :
    Q.obj (O X.level) ≅ F₀.obj (op X.level) :=
  (Q.mapIso (ψ X)).symm ≪≫ η.app (op X)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Preadditive T] [Linear Λ T]
  [Q.Linear Λ] in
/-- The comparisons at scaled levels intertwine the transported maps with the scaled maps. -/
theorem cmScaledComparisonAt_naturality {X Y : CMScaledLevel D ρ p} (b : X ⟶ Y) :
    Q.map (cmScaledTransport D ρ p G O ψ b) ≫ (cmScaledComparisonAt D ρ p Λ F₀ G O ψ Q η X).hom =
      (cmScaledComparisonAt D ρ p Λ F₀ G O ψ Q η Y).hom ≫
        (((harrisCoefficientPrime p : Λ) ^ (Y.scale - X.scale)) •
          F₀.map (CMScaledLevel.Hom.hom b).op) := by
  change Q.map (cmScaledTransport D ρ p G O ψ b) ≫ Q.map (ψ X).inv ≫ η.hom.app (op X) =
    (Q.map (ψ Y).inv ≫ η.hom.app (op Y)) ≫ (cmScaledPresheaf D ρ p Λ F₀).map b.op
  simp only [cmScaledTransport, Q.map_comp, Category.assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc Q (ψ X).hom (ψ X).inv, Iso.hom_inv_id,
    Q.map_id, Category.id_comp]
  exact congrArg (fun t => Q.map (ψ Y).inv ≫ t) (η.hom.naturality b.op)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- If raising the exponent acts by the corresponding power of the coefficient prime, the
comparison at a scaled level does not depend on its exponent. -/
theorem cmScaledComparisonAt_raise (hℓ : (harrisCoefficientPrime p : Λ) ≠ 0)
    (hraise : CMScaledTransportRaise D ρ p Λ G O ψ) (U : SmallCMLevel D) (s : ℕ) :
    (cmScaledComparisonAt D ρ p Λ F₀ G O ψ Q η ⟨U, s⟩).hom =
      (cmScaledComparisonAt D ρ p Λ F₀ G O ψ Q η ⟨U, 0⟩).hom := by
  have h := cmScaledComparisonAt_naturality D ρ p Λ F₀ G O ψ Q η
    (CMScaledLevel.raise D ρ p U (Nat.zero_le s))
  have hr : cmScaledTransport D ρ p G O ψ (CMScaledLevel.raise D ρ p U (Nat.zero_le s)) =
      ((harrisCoefficientPrime p : Λ) ^ s) • 𝟙 (O U) := by
    rw [hraise U (Nat.zero_le s), Nat.sub_zero]
  have hid : F₀.map (CMScaledLevel.Hom.hom (CMScaledLevel.raise D ρ p U (Nat.zero_le s))).op =
      𝟙 (F₀.obj (op U)) := by
    change F₀.map (𝟙 (op U)) = 𝟙 (F₀.obj (op U))
    exact F₀.map_id (op U)
  have hs : (⟨U, s⟩ : CMScaledLevel D ρ p).scale - (⟨U, 0⟩ : CMScaledLevel D ρ p).scale = s :=
    Nat.sub_zero s
  rw [hr, hid, hs, Q.map_smul, Q.map_id, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Category.comp_id] at h
  have hpow : ((harrisCoefficientPrime p : Λ) ^ s) ≠ 0 := pow_ne_zero _ hℓ
  have hc := congrArg (fun m => ((harrisCoefficientPrime p : Λ) ^ s)⁻¹ • m) h
  simp only [smul_smul, inv_mul_cancel₀ hpow, one_smul] at hc
  exact hc.symm

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- The comparisons at exponent zero intertwine the descended maps with the maps of `F₀`. -/
theorem cmScaledComparisonAt_descent (hℓ : (harrisCoefficientPrime p : Λ) ≠ 0)
    (hraise : CMScaledTransportRaise D ρ p Λ G O ψ) {V U : SmallCMLevel D} (b : V ⟶ U) :
    Q.map (cmScaledDescentMap D ρ p Λ G O ψ b) ≫
        (cmScaledComparisonAt D ρ p Λ F₀ G O ψ Q η ⟨V, 0⟩).hom =
      (cmScaledComparisonAt D ρ p Λ F₀ G O ψ Q η ⟨U, 0⟩).hom ≫ F₀.map b.op := by
  have hb := cmScaledComparisonAt_naturality D ρ p Λ F₀ G O ψ Q η (cmScaledLevelLeast D ρ p b)
  have hs : (⟨U, cmHarrisLatticeExponent D ρ p b⟩ : CMScaledLevel D ρ p).scale -
      (⟨V, 0⟩ : CMScaledLevel D ρ p).scale = cmHarrisLatticeExponent D ρ p b :=
    Nat.sub_zero _
  have hhom : CMScaledLevel.Hom.hom (cmScaledLevelLeast D ρ p b) = b := rfl
  rw [hs, hhom, cmScaledComparisonAt_raise D ρ p Λ F₀ G O ψ Q η hℓ hraise U
    (cmHarrisLatticeExponent D ρ p b), Linear.comp_smul] at hb
  rw [cmScaledDescentMap, Q.map_smul, Linear.smul_comp, hb, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero _ hℓ), one_smul]

/-- A comparison which commutes with the scaled arrows descends to a natural comparison over
unscaled levels by cancellation of the factors in the transporter maps. -/
def cmScaledDescentIsoOfScaledNaturality (hℓ : (harrisCoefficientPrime p : Λ) ≠ 0)
    (hraise : CMScaledTransportRaise D ρ p Λ G O ψ)
    (hshift : CMScaledTransportShift D ρ p G O ψ) :
    cmScaledDescent D ρ p (G := G) (O := O) (ψ := ψ) hℓ hraise hshift ⋙ Q ≅ F₀ :=
  NatIso.ofComponents (fun U => cmScaledComparisonAt D ρ p Λ F₀ G O ψ Q η ⟨U.unop, 0⟩)
    (fun b => cmScaledComparisonAt_descent D ρ p Λ F₀ G O ψ Q η hℓ hraise b.unop)

end Descent

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
