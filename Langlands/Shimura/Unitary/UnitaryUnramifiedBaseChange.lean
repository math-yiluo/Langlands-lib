import Langlands.Shimura.Unitary.UnitaryLocalPoints
import Langlands.Shimura.Unitary.KottwitzBaseChange
import Langlands.Automorphic.LocalSphericalHecke

/-! # Unramified base change at a good prime for the rational unitary group

For a central simple CM datum `D`, a finite place `p` of `ℚ` and a standard unramified chart
`c` of the similitude group at `p`, this file restricts the chart to the unitary group
`G₀ = D.rationalUnitaryGroupScheme`: the hyperspecial subgroup, the Borel subgroup and the
diagonal torus of `G₀(ℚ_p)` are the preimages of those of the chart under the inclusion
`G₀(ℚ_p) → G(ℚ_p)`. It defines the unramified principal series of `G₀(ℚ_p)`, the base-change
Satake parameters of an unramified character of the torus at the places of the CM field above
`p`, and the relation `IsUnramifiedBaseChange`: a representation of `G₀(ℚ_p)` is unramified
for the hyperspecial subgroup of the chart and associated by base change to a family of local
components of `GL_n` at the places above `p`.

See `UnitaryUnramifiedBaseChange.md`.
-/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open CategoryTheory Opposite AlgebraicGeometry
open scoped NumberField TensorProduct CategoryTheory.MonObj

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.KottwitzUnramified

variable {E K A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

section Lift

variable (p : Langlands.Global.FinitePlace ℚ)

/-- The point of `G₀(ℚ_p)` lying under a local similitude of multiplier one. -/
def unitaryLocalLift (g : LocalPoints D.toSecondKindInvolution p)
    (hg : AlgebraInvolution.Points.multiplier D.rationalInvolution (p.adicCompletion ℚ) g = 1) :
    PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr p) :=
  (D.unitaryLocalPointsEquiv p).symm
    ((D.rationalInvolution.baseChange (p.adicCompletion ℚ)).unitaryEquivKernel.symm ⟨g, hg⟩)

omit [IsScalarTower E K A] in
@[simp] theorem unitaryLocalInclusion_lift (g : LocalPoints D.toSecondKindInvolution p)
    (hg : AlgebraInvolution.Points.multiplier D.rationalInvolution (p.adicCompletion ℚ) g = 1) :
    D.unitaryLocalInclusion p (D.unitaryLocalLift p g hg) = g := by
  change (D.rationalInvolution.baseChange (p.adicCompletion ℚ)).unitaryInclusion
    ((D.unitaryLocalPointsEquiv p) ((D.unitaryLocalPointsEquiv p).symm _)) = g
  rw [MulEquiv.apply_symm_apply]
  exact congrArg Subtype.val
    ((D.rationalInvolution.baseChange (p.adicCompletion ℚ)).unitaryEquivKernel.apply_symm_apply
      ⟨g, hg⟩)

omit [IsScalarTower E K A] in
/-- The image of a point of `G₀(ℚ_p)` has multiplier one. -/
theorem unitaryLocalInclusion_multiplier
    (x : PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr p)) :
    AlgebraInvolution.Points.multiplier D.rationalInvolution (p.adicCompletion ℚ)
      (D.unitaryLocalInclusion p x) = 1 := rfl

end Lift

section Chart

variable {D}
variable {p : Langlands.Global.FinitePlace ℚ} (c : UnramifiedChart D.toSecondKindInvolution p n)

/-- **The hyperspecial subgroup of `G₀(ℚ_p)` attached to the chart**: the points of
`G₀(ℚ_p)` lying in the level `c.level` of the chart, that is, whose matrix coordinates and
those of their inverses are integral. -/
def unitaryLevel : Subgroup (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr p)) :=
  c.level.comap (D.unitaryLocalInclusion p)

/-- The Borel subgroup of `G₀(ℚ_p)` in the chart: upper triangular matrix coordinates. -/
def unitaryBorel : Subgroup (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr p)) :=
  c.borel.comap (D.unitaryLocalInclusion p)

/-- The diagonal torus of `G₀(ℚ_p)` in the chart: diagonal matrix coordinates. -/
def unitaryTorus : Subgroup (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr p)) :=
  c.torus.comap (D.unitaryLocalInclusion p)

omit [IsScalarTower E K A] in
theorem mem_unitaryLevel (x : PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr p)) :
    x ∈ unitaryLevel c ↔ D.unitaryLocalInclusion p x ∈ c.level := Iff.rfl

omit [IsScalarTower E K A] in
theorem mem_unitaryBorel (x : PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr p)) :
    x ∈ unitaryBorel c ↔ D.unitaryLocalInclusion p x ∈ c.borel := Iff.rfl

omit [IsScalarTower E K A] in
theorem mem_unitaryTorus (x : PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr p)) :
    x ∈ unitaryTorus c ↔ D.unitaryLocalInclusion p x ∈ c.torus := Iff.rfl

theorem unitaryTorus_le_unitaryBorel : unitaryTorus c ≤ unitaryBorel c :=
  fun _ h => c.torus_le_borel h

/-- The point of the diagonal torus of `G₀(ℚ_p)` under a point of multiplier one of the
torus of the chart. -/
def unitaryTorusLift (t : c.torus)
    (ht : AlgebraInvolution.Points.multiplier D.rationalInvolution (p.adicCompletion ℚ) t.1 = 1) :
    unitaryTorus c :=
  ⟨D.unitaryLocalLift p t.1 ht, by
    rw [mem_unitaryTorus, unitaryLocalInclusion_lift]
    exact t.2⟩

omit [IsScalarTower E K A] in
@[simp] theorem unitaryLocalInclusion_torusLift (t : c.torus)
    (ht : AlgebraInvolution.Points.multiplier D.rationalInvolution (p.adicCompletion ℚ) t.1 = 1) :
    D.unitaryLocalInclusion p (unitaryTorusLift c t ht : unitaryTorus c).1 = t.1 :=
  D.unitaryLocalInclusion_lift p t.1 ht

/-- The image in the Borel subgroup of the chart of a point of the Borel subgroup of
`G₀(ℚ_p)`. -/
def unitaryBorelInclusion : unitaryBorel c →* c.borel :=
  (D.unitaryLocalInclusion p).subgroupComap c.borel

/-- The diagonal part of a point of the Borel subgroup of `G₀(ℚ_p)`: the diagonal part
`UnramifiedChart.torusProjection` in the chart, which again has multiplier one. -/
def unitaryTorusPart (b : unitaryBorel c) : unitaryTorus c :=
  unitaryTorusLift c (c.torusProjection (unitaryBorelInclusion c b)) rfl

theorem unitaryLocalInclusion_torusPart (b : unitaryBorel c) :
    D.unitaryLocalInclusion p (unitaryTorusPart c b).1 =
      (c.torusProjection (unitaryBorelInclusion c b)).1 :=
  unitaryLocalInclusion_torusLift c _ _

/-- **The projection of the Borel subgroup of `G₀(ℚ_p)` onto its diagonal torus**, taking
diagonal parts in the chart. -/
def unitaryTorusProjection : unitaryBorel c →* unitaryTorus c where
  toFun := unitaryTorusPart c
  map_one' := by
    apply Subtype.ext
    apply D.unitaryLocalInclusion_injective p
    rw [unitaryLocalInclusion_torusPart, map_one, map_one]
    exact (map_one (D.unitaryLocalInclusion p)).symm
  map_mul' a b := by
    apply Subtype.ext
    apply D.unitaryLocalInclusion_injective p
    rw [Subgroup.coe_mul, map_mul, unitaryLocalInclusion_torusPart,
      unitaryLocalInclusion_torusPart, unitaryLocalInclusion_torusPart, map_mul, map_mul]
    rfl

/-- On the torus the projection is the identity. -/
theorem unitaryTorusProjection_of_mem_torus (t : unitaryBorel c) (ht : t.1 ∈ unitaryTorus c) :
    (unitaryTorusProjection c t : PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr p)) =
      t := by
  apply D.unitaryLocalInclusion_injective p
  exact (unitaryLocalInclusion_torusPart c t).trans
    (c.torusProjection_of_mem_torus (unitaryBorelInclusion c t) ht)

/-- A character of the diagonal torus of `G₀(ℚ_p)` is unramified when it is trivial on the
integral points of the torus, its intersection with the hyperspecial subgroup of the chart. -/
def IsUnitaryUnramifiedCharacter {k : Type*} [Monoid k] (ξ : unitaryTorus c →* kˣ) : Prop :=
  ∀ t : unitaryTorus c,
    (t : PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr p)) ∈ unitaryLevel c → ξ t = 1

/-- The line on which the Borel subgroup of `G₀(ℚ_p)` acts through the torus projection and
a character `ξ` of the torus. -/
def unitaryBorelLine {k : Type*} [Field k] (ξ : unitaryTorus c →* kˣ) :
    Representation k (unitaryBorel c) k :=
  (Algebra.lmul k k).toMonoidHom.comp ((Units.coeHom k).comp (ξ.comp (unitaryTorusProjection c)))

theorem unitaryBorelLine_apply {k : Type*} [Field k] (ξ : unitaryTorus c →* kˣ)
    (b : unitaryBorel c) (x : k) :
    unitaryBorelLine c ξ b x = (ξ (unitaryTorusProjection c b) : k) * x := rfl

/-- **The (unnormalized) unramified principal series of `G₀(ℚ_p)`** over a field `Ω`: the
smooth induction from the Borel subgroup of the line `unitaryBorelLine ξ`, that is, the
functions `f` on `G₀(ℚ_p)` with `f(b g) = ξ(b) f(g)` that are invariant under right
translation by an open subgroup, with `G₀(ℚ_p)` acting by right translation. -/
def unitaryPrincipalSeries {Ω : Type*} [Field Ω] (ξ : unitaryTorus c →* Ωˣ) :
    SmoothRep Ω (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr p)) :=
  SmoothRep.of (Induction.smoothInduced (unitaryBorel c) (unitaryBorelLine c ξ))
    (Induction.smoothInduced_smooth (unitaryBorel c) (unitaryBorelLine c ξ))

/-- The point `λ(p)` of the diagonal torus of `G₀(ℚ_p)` attached to a cocharacter `λ` of
multiplier exponent zero: matrix coordinates `diag(p^{m w k})`. -/
def unitaryCocharPoint (m : localCocharacters E K p n) (hm : m.1.2 = 0) : unitaryTorus c :=
  unitaryTorusLift c (c.cocharHom (Multiplicative.ofAdd m)) (by
    change rationalPrimeUnit p ^ m.1.2 = 1
    rw [hm, zpow_zero])

theorem unitaryLocalInclusion_cocharPoint (m : localCocharacters E K p n) (hm : m.1.2 = 0) :
    D.unitaryLocalInclusion p (unitaryCocharPoint c m hm).1 =
      (c.cocharHom (Multiplicative.ofAdd m)).1 :=
  unitaryLocalInclusion_torusLift c _ _

omit [NumberField E] in
/-- The cocharacters `λ_{w,k}` have multiplier exponent zero. -/
theorem positionCocharacter_snd (w : FinitePlacesAbove K p) (k : Fin n) :
    (positionCocharacter E p n w k).1.2 = 0 := rfl

/-- The point `λ_{w,k}(p) = d θ(d)⁻¹` of the diagonal torus of `G₀(ℚ_p)`, for `d` the
diagonal matrix with entry `p` at position `k` of the place `w` and `1` elsewhere: the image
of `d` under the norm map `N_w(t) = t θ(t)⁻¹` of base change. -/
def unitaryPositionPoint (w : FinitePlacesAbove K p) (k : Fin n) : unitaryTorus c :=
  unitaryCocharPoint c (positionCocharacter E p n w k) (positionCocharacter_snd w k)

theorem unitaryLocalInclusion_positionPoint (w : FinitePlacesAbove K p) (k : Fin n) :
    D.unitaryLocalInclusion p (unitaryPositionPoint c w k).1 =
      (c.cocharHom (Multiplicative.ofAdd (positionCocharacter E p n w k))).1 :=
  unitaryLocalInclusion_cocharPoint c _ _

/-- The value of the unitarily normalized character at `λ_{w,k}(p)`:
`ξ(λ_{w,k}(p)) · (√p)^{f_w (n - 1 - 2k)}`, positions numbered `k = 0, …, n - 1`. Here `s` is
the chosen square root of `p`; the factor is `δ^{-1/2}(λ_{w,k}(p))` for the modulus character
`δ` of the Borel subgroup, so the value is `χ(N_w(d))` for the character `χ = ξ δ^{-1/2}` whose
normalized induction is the unnormalized induction of `ξ`. -/
def unitaryPositionValue {L : Type*} [Field L] (s : SqrtPrime p L) (ξ : unitaryTorus c →* Lˣ)
    (w : FinitePlacesAbove K p) (k : Fin n) : Lˣ :=
  ξ (unitaryPositionPoint c w k) *
    s.1 ^ ((inertiaDegree w : ℤ) * ((n : ℤ) - 1 - 2 * (k : ℤ)))

/-- **The base-change Satake parameter** at a place `w ∣ p` of the CM field of an unramified
character `ξ` of the diagonal torus of `G₀(ℚ_p)`, for complex coefficients and the positive
square root of `p`: the multiset of the values `χ(N_w(d_k))`, `k = 0, …, n - 1`, of the
unitarily normalized character `χ = ξ δ^{-1/2}`. -/
def unitaryBaseChangeEigenvalues (ξ : unitaryTorus c →* ℂˣ) (w : FinitePlacesAbove K p) :
    Langlands.Unramified.Eigenvalues n :=
  symOfFn (unitaryPositionValue c (complexSqrtPrime p) ξ w)

/-- The points at the conjugate place are the inverses:
`λ_{w̄, rev k}(p) = λ_{w,k}(p)⁻¹`. -/
theorem unitaryPositionPoint_placeConj (w : FinitePlacesAbove K p) (k : Fin n) :
    unitaryPositionPoint c (placeConj (E := E) p w) (Fin.rev k) =
      (unitaryPositionPoint c w k)⁻¹ := by
  apply Subtype.ext
  apply D.unitaryLocalInclusion_injective p
  rw [Subgroup.coe_inv, map_inv, unitaryLocalInclusion_positionPoint,
    unitaryLocalInclusion_positionPoint, positionCocharacter_placeConj, ofAdd_neg, map_inv,
    Subgroup.coe_inv]

/-- The normalized position values at the conjugate place are the inverses. -/
theorem unitaryPositionValue_placeConj {L : Type*} [Field L] (s : SqrtPrime p L)
    (ξ : unitaryTorus c →* Lˣ) (w : FinitePlacesAbove K p) (k : Fin n) :
    unitaryPositionValue c s ξ (placeConj (E := E) p w) (Fin.rev k) =
      (unitaryPositionValue c s ξ w k)⁻¹ := by
  rw [unitaryPositionValue, unitaryPositionValue, unitaryPositionPoint_placeConj, map_inv,
    inertiaDegree_placeConj, rev_val_cast, mul_inv, ← zpow_neg]
  congr 2
  ring

/-- **Conjugate self-duality**: the base-change parameter at the conjugate place `w̄`
consists of the inverses of the base-change parameter at `w`. -/
theorem unitaryBaseChangeEigenvalues_placeConj (ξ : unitaryTorus c →* ℂˣ)
    (w : FinitePlacesAbove K p) :
    unitaryBaseChangeEigenvalues c ξ (placeConj (E := E) p w) =
      (unitaryBaseChangeEigenvalues c ξ w).map (fun z => z⁻¹) := by
  have hf : unitaryPositionValue c (complexSqrtPrime p) ξ (placeConj (E := E) p w) =
      (fun z => z⁻¹) ∘ unitaryPositionValue c (complexSqrtPrime p) ξ w ∘ Fin.revPerm := by
    funext k
    have h := unitaryPositionValue_placeConj c (complexSqrtPrime p) ξ w (Fin.rev k)
    rw [Fin.rev_rev] at h
    simp [h]
  rw [unitaryBaseChangeEigenvalues, unitaryBaseChangeEigenvalues, hf, symOfFn_map]
  change symOfFn (((fun z => z⁻¹) ∘ unitaryPositionValue c (complexSqrtPrime p) ξ w) ∘
    Fin.revPerm) = _
  rw [symOfFn_comp_perm]

/-- A character of the diagonal torus of the chart restricts to the diagonal torus of
`G₀(ℚ_p)`. -/
def unitaryTorusInclusion : unitaryTorus c →* c.torus :=
  (D.unitaryLocalInclusion p).subgroupComap c.torus

/-- The position values of a character of the diagonal torus of the similitude group are
those of its restriction to the diagonal torus of `G₀(ℚ_p)`. -/
theorem unitaryPositionValue_restrict {L : Type*} [Field L] (s : SqrtPrime p L)
    (ξ : c.torus →* Lˣ) (w : FinitePlacesAbove K p) (k : Fin n) :
    unitaryPositionValue c s (ξ.comp (unitaryTorusInclusion c)) w k = c.positionValue s ξ w k := by
  have h : unitaryTorusInclusion c (unitaryPositionPoint c w k) =
      c.cocharHom (Multiplicative.ofAdd (positionCocharacter E p n w k)) :=
    Subtype.ext (unitaryLocalInclusion_positionPoint c w k)
  rw [unitaryPositionValue, UnramifiedChart.positionValue, MonoidHom.comp_apply, h]

/-- The base-change parameters of a character of the diagonal torus of the similitude group
are those of its restriction to the diagonal torus of `G₀(ℚ_p)`. -/
theorem unitaryBaseChangeEigenvalues_restrict (ξ : c.torus →* ℂˣ) (w : FinitePlacesAbove K p) :
    unitaryBaseChangeEigenvalues c (ξ.comp (unitaryTorusInclusion c)) w =
      c.baseChangeEigenvalues ξ w := by
  change symOfFn _ = symOfFn _
  congr 1
  funext k
  exact unitaryPositionValue_restrict c _ ξ w k

end Chart

section BaseChange

variable {r : ℕ} {D : CentralSimpleUnitaryData E K A (r + 1)}
variable {p : Langlands.Global.FinitePlace ℚ}
  (c : UnramifiedChart D.toSecondKindInvolution p (r + 1))

/-- **Unramified base change at a good prime.** A complex representation `τ` of `G₀(ℚ_p)` is
unramified for the hyperspecial subgroup `unitaryLevel c` of the chart `c` and associated by
base change to the family `π = (π_u)_{u ∣ p}` of local components of `GL_n` at the places `u`
of the CM field above `p` (`n = r + 1`): `τ` has a nonzero vector fixed by `unitaryLevel c`,
and there is an unramified character `ξ` of the diagonal torus of `G₀(ℚ_p)` such that `τ` is a
subquotient of the unramified principal series of `ξ` and every `π_u` has the spherical Hecke
spectrum `unitaryBaseChangeEigenvalues c ξ u`, the multiset of the values of the normalized
character `ξ δ^{-1/2}` on the norms `N_u(d_k) = d_k θ(d_k)⁻¹` of the diagonal matrices `d_k`
with one entry `p`. -/
def IsUnramifiedBaseChange {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (τ : Representation ℂ (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr p)) Y)
    (π : ∀ u : FinitePlacesAbove K p, Langlands.Automorphic.LocalRealization K (r + 1) u.1) :
    Prop :=
  Langlands.fixedVectors τ (unitaryLevel c) ≠ ⊥ ∧
    ∃ ξ : unitaryTorus c →* ℂˣ, IsUnitaryUnramifiedCharacter c ξ ∧
      IsSubquotientOf (unitaryPrincipalSeries c ξ).representation τ ∧
      ∀ u : FinitePlacesAbove K p,
        (π u).HasSphericalHeckeSpectrum (unitaryBaseChangeEigenvalues c ξ u)

end BaseChange

end Langlands.Shimura.CentralSimpleUnitaryData
