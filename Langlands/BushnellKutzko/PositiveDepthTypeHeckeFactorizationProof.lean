import Langlands.BushnellKutzko.PositiveDepthTypeHeckeFactorizationTransport
import Langlands.BushnellKutzko.SimpleTypeFactorization

/-! # Factorization of the intertwining double cosets of a simple type of kind (a) along
simple reflections: proof -/

namespace Langlands.BushnellKutzko

universe uF uρ

/-- **Consequence of BK93 (5.5.11), (5.6.11)–(5.6.13) and (1.6.1).** The factorization of the
intertwining double cosets of a simple type of kind (a) in `B_β^×`, in `GL_n(F)`: the
factorization in `Aut_F(F^n)`, transported along `Matrix.GeneralLinearGroup.toLin`. -/
theorem positiveDepthTypeHeckeFactorization :
    PositiveDepthTypeHeckeFactorizationStatement.{uF, uρ} :=
  positiveDepthTypeHeckeFactorization_of_aut fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h y hyD hyI =>
    simpleTypeData_exists_factorization h y hyD hyI

end Langlands.BushnellKutzko
