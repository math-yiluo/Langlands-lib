import Langlands.Endoscopy.Cover.CoverSquare

/-! # Functoriality of pseudo-universal torus covers -/

noncomputable section
namespace Langlands.Endoscopy.Cover

universe u v r s

variable {Γ M N : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [AddCommGroup N]
  {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
  (f : Representation.IntertwiningMap τ ρ)
  {W : Type v} [Group W] [TopologicalSpace W] (q : W →ₜ* Γ)

/-- Restriction on ordinary cocycles. -/
def ordinaryPull : ordinaryCocycles ρ q →* ordinaryCocycles τ q where
  toFun z := ⟨⟨fun w => analyticPull f (z.val w), (analyticPull f).continuous.comp z.val.continuous⟩,
    fun w v => by
      change analyticPull f (z.val (w*v)) = _
      rw [z.property, map_mul, analyticPull_smul]
      rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Contravariance on the bounded pairs in (2.2.1), including the
specified Galois cocycle. -/
def boundedPull : BoundedPairs ρ q →ₜ* BoundedPairs τ q where
  toFun a :=
    let x := BoundedPairs.rep ρ q a
    let b : C(W, AnalyticDual τ) := ⟨fun w => analyticPull f (x.val.2 w),
      (analyticPull f).continuous.comp x.val.2.continuous⟩
    (BoundedPairs.rep τ q).symm ⟨(adjointCocycle f x.val.1,b), by
      constructor
      · obtain ⟨U,hU,ha⟩ := x.property.1
        exact ⟨analyticPull f '' U,hU.image (analyticPull f).continuous,
          fun w => ⟨x.val.2 w,ha w,rfl⟩⟩
      · intro w v
        change analyticPull f (x.val.2 (w*v)) = _
        rw [x.property.2, map_mul, map_mul, analyticPull_smul]
        rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_of_discreteTopology

/-- Covariant map of the compact kernels. -/
abbrev torusKernelHom := PontryaginDual.map (adjointCocycle f)

variable {T : Type r} {U : Type s} [CommGroup T] [CommGroup U]
  [TopologicalSpace T] [TopologicalSpace U]
  (L : ordinaryCocycles ρ q →* (T →ₜ* ℂˣ)) (J : ordinaryCocycles τ q →* (U →ₜ* ℂˣ))
  (d : U →ₜ* T) (hL : IsOrdinaryTorusLLC ρ q L) (hJ : IsOrdinaryTorusLLC τ q J)

private theorem pull_mem (hn : IsNaturalTorusLLC f q L J d)
    (x : UniversalTorusCover τ q J hJ) :
    (d x.val.1, PontryaginDual.map (boundedPull f q) x.val.2) ∈
      dualPullback (negativeDifferential ρ q) (unitaryCorrespondence ρ q L hL) := by
  intro k
  let l : (negativeDifferential τ q).ker := ⟨boundedPull f q k.val, by
    change adjointCocycle f (negativeDifferential ρ q k.val) = 1
    rw [MonoidHom.mem_ker.mp k.property, map_one]⟩
  refine (x.property l).trans ?_
  apply Circle.ext
  exact congrArg Units.val (hn (kernelCocycle ρ q k) (kernelCocycle τ q l) (fun _ => rfl) x.val.1)

/-- Covariance on the torus covers by precomposition on the evaluation
coordinate and the given map on the base. -/
def universalTorusMap (hn : IsNaturalTorusLLC f q L J d) :
    UniversalTorusCover τ q J hJ →ₜ* UniversalTorusCover ρ q L hL where
  toFun x := ⟨(d x.val.1, PontryaginDual.map (boundedPull f q) x.val.2),
    pull_mem f q L J d hL hJ hn x⟩
  map_one' := Subtype.ext (Prod.ext (map_one d) rfl)
  map_mul' x y := Subtype.ext (Prod.ext (map_mul d x.val.1 y.val.1) rfl)
  continuous_toFun := ((d.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    ((PontryaginDual.map (boundedPull f q)).continuous.comp
      (continuous_snd.comp continuous_subtype_val))).subtype_mk _

/-- Uniqueness in the evaluation model and naturality on the full character
formula, including the ordinary factor for a nonunitary parameter. -/
def TorusFunctorAt (hn : IsNaturalTorusLLC f q L J d)
    (hρ : BoundedCochainLifting ρ q) (hτ : BoundedCochainLifting τ q) : Prop :=
  let D := universalTorusExtension τ q J hJ hτ
  let R := universalTorusExtension ρ q L hL hρ
  let z := universalTorusMap f q L J d hL hJ hn
  Over D R (torusKernelHom f).toMonoidHom d.toMonoidHom z.toMonoidHom ∧
  (∀ x a, (z x).val.2 a = x.val.2 (boundedPull f q a)) ∧
  (∀ y : UniversalTorusCover τ q J hJ →ₜ* UniversalTorusCover ρ q L hL,
    (∀ x, R.rightHom (y x) = d (D.rightHom x)) →
    (∀ x a, (y x).val.2 a = x.val.2 (boundedPull f q a)) → y = z) ∧
  ∀ (a : BoundedPairs ρ q) (b : ordinaryCocycles ρ q) (x : UniversalTorusCover τ q J hJ),
    Circle.toUnits ((z x).val.2 a) * L b (R.rightHom (z x)) =
      Circle.toUnits (x.val.2 (boundedPull f q a)) * J (ordinaryPull f q b) (D.rightHom x)

/-- Kaletha, Proposition 2.2.3, in the pullback model with the ordinary
local correspondence and its functoriality as input. -/
def TorusFunctorStatement : Prop :=
  ∀ {Γ M N : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [AddCommGroup N]
    {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
    (f : Representation.IntertwiningMap τ ρ) {W : Type v} [Group W] [TopologicalSpace W]
    (q : W →ₜ* Γ) {T : Type r} {U : Type s} [CommGroup T] [CommGroup U]
    [TopologicalSpace T] [TopologicalSpace U] (L : ordinaryCocycles ρ q →* (T →ₜ* ℂˣ))
    (J : ordinaryCocycles τ q →* (U →ₜ* ℂˣ)) (d : U →ₜ* T)
    (hL : IsOrdinaryTorusLLC ρ q L) (hJ : IsOrdinaryTorusLLC τ q J)
    (hn : IsNaturalTorusLLC f q L J d) (hρ : BoundedCochainLifting ρ q)
    (hτ : BoundedCochainLifting τ q), TorusFunctorAt f q L J d hL hJ hn hρ hτ

end Langlands.Endoscopy.Cover
